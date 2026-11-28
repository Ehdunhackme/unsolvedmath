"""Run the unmodified Left to Solve checker on exact pinned dependencies.

Only the target's transitive source imports are staged. No Lean declaration or
checker content is rewritten. The receipt records every staged input's SHA256.
"""
import argparse
import hashlib
import json
import os
import re
import shlex
import shutil
import subprocess
import time
from pathlib import Path

parser = argparse.ArgumentParser()
parser.add_argument('--problem', required=True)
parser.add_argument('--source', type=Path, required=True)
parser.add_argument('--checker', type=Path, required=True)
parser.add_argument('--fc', type=Path, required=True)
parser.add_argument('--stage', type=Path, required=True)
parser.add_argument('--output', type=Path, required=True)
parser.add_argument('--lean-threads', type=int, default=0)
parser.add_argument('--lean-memory-mb', type=int, default=0)
args = parser.parse_args()
if not 0 <= args.lean_threads <= 32 or not 0 <= args.lean_memory_mb <= 16384:
    raise SystemExit('Invalid compiler resource limit')
resource_flags = []
if args.lean_threads:
    resource_flags.append(f'-j{args.lean_threads}')
if args.lean_memory_mb:
    resource_flags.append(f'-M{args.lean_memory_mb}')
if not re.fullmatch(r"[A-Za-z0-9_.'-]+", args.problem):
    raise SystemExit('Invalid problem ID')
repo, stage, out = args.checker.resolve(), args.stage.resolve(), args.output.resolve()
stage.mkdir(parents=True, exist_ok=True)
out.mkdir(parents=True, exist_ok=True)
copied = {}

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def copy(relative):
    source, target = repo / relative, stage / relative
    target.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(source, target)
    copied[relative] = digest(source)
    return source

for name in ['check.sh', 'lint.py', 'oma_audit.lean']:
    copy('tools/' + name)
for name in ['catalog.json', 'extra.json', 'extra2.json', 'extra3.json.gz']:
    if (repo / 'data' / name).exists():
        copy('data/' + name)
modules = {}
for directory, prefix in [('reductions', 'OMAReductions.R_'), ('statements', 'OMAStatements.S_')]:
    for path in (repo / directory).glob('*.lean'):
        modules[prefix + re.sub('[^A-Za-z0-9]', '_', path.stem)] = f'{directory}/{path.name}'

def visit(relative):
    if relative in copied:
        return
    source = copy(relative)
    for module in re.findall(r'^import\s+(\S+)', source.read_text(), re.M):
        if module in modules:
            visit(modules[module])

is_reduction = re.fullmatch(r'.+\.R\d{1,2}', args.problem) is not None
folder = 'reductions' if is_reduction else 'proofs'
target = args.problem.rsplit('.R', 1)[0] if is_reduction else args.problem
while True:
    match = re.fullmatch(r'(.+)\.R(\d{1,2})\.H([1-4])', target)
    if not match:
        break
    visit(f'reductions/{match[1]}.R{match[2]}.lean')
    target = match[1]
if (repo / 'statements' / f'{target}.lean').exists():
    visit(f'statements/{target}.lean')
submission = stage / folder / f'{args.problem}.lean'
submission.parent.mkdir(exist_ok=True)
shutil.copyfile(args.source, submission)
for module in re.findall(r'^import\s+(\S+)', submission.read_text(), re.M):
    if module in modules:
        visit(modules[module])

def git_head(path):
    return subprocess.check_output(['git', '-C', str(path), 'rev-parse', 'HEAD'], text=True).strip()

manifest = {
    'problem': args.problem,
    'checker_repository': 'https://github.com/GuillaumeBAUD-coder/open-math-agents',
    'checker_commit': git_head(repo),
    'formal_conjectures_commit': git_head(args.fc),
    'mathlib_commit': git_head(args.fc / '.lake/packages/mathlib'),
    'sources_sha256': copied,
    'submission_sha256': digest(submission),
    'repository_commit': os.environ.get('GITHUB_SHA'),
    'external_source_url': os.environ.get('AUDIT_SOURCE_URL') or None,
    'compiler_resource_flags': resource_flags,
    'run_url': 'https://github.com/' + os.environ.get('GITHUB_REPOSITORY', '') + '/actions/runs/' + os.environ.get('GITHUB_RUN_ID', ''),
}
(out / 'inputs.json').write_text(json.dumps(manifest, indent=2) + '\n')
env = dict(os.environ, OMA_FC=str(args.fc.resolve()))
# The official verdict retains only the last 6000 characters. Preserve the
# complete compiler output externally without changing checker sources,
# compiler arguments, output seen by the checker, or its exit status.
real_lake = shutil.which('lake')
if real_lake is None:
    raise SystemExit('lake is not available on PATH')
diagnostic_bin = stage / 'diagnostic-bin'
diagnostic_bin.mkdir(exist_ok=True)
wrapper = diagnostic_bin / 'lake'
wrapper.write_text(
    '#!/usr/bin/env bash\n'
    'set -o pipefail\n'
    'if [[ "${1:-}" == env && "${2:-}" == lean ]]; then\n'
    '  shift 2\n'
    + '  ' + shlex.quote(real_lake) + ' env lean ' + shlex.join(resource_flags)
    + ' "$@" 2>&1 | tee -a "$OMA_FULL_COMPILER_LOG"\n'
    '  rc=${PIPESTATUS[0]}\n'
    'else\n'
    + '  ' + shlex.quote(real_lake) + ' "$@" 2>&1 | tee -a "$OMA_FULL_COMPILER_LOG"\n'
    '  rc=${PIPESTATUS[0]}\n'
    'fi\n'
    'exit "$rc"\n'
)
wrapper.chmod(0o755)
env['PATH'] = str(diagnostic_bin) + os.pathsep + env['PATH']
env['OMA_FULL_COMPILER_LOG'] = str(out / 'compiler-full.log')
(out / 'diagnostic-capture.json').write_text(json.dumps({
    'executable': real_lake,
    'wrapper_sha256': digest(wrapper),
    'checker_modified': False,
    'compiler_arguments_modified': bool(resource_flags),
    'compiler_resource_flags': resource_flags,
    'resource_flags_scope': 'Worker count and memory limit only; target, proof, kernel, axiom rules and checker timeout are unchanged.',
    'purpose': 'Retain complete stdout/stderr in addition to the official truncated verdict log',
}, indent=2) + '\n')
result = subprocess.Popen(['bash', 'tools/check.sh', f'{folder}/{args.problem}.lean', str(out / 'verdict.json')], cwd=stage, env=env)
# Mirror the externally captured log to the runner log while checking. The
# checker still receives exactly the original stdout/stderr. This preserves
# diagnostics if the runner terminates before artifact upload can execute.
offset = 0
started = time.monotonic()
last_heartbeat = started

def resource_snapshot():
    snapshot = {'elapsed_seconds': int(time.monotonic() - started)}
    for name in ['memory.current', 'memory.peak', 'memory.max', 'memory.events']:
        path = Path('/sys/fs/cgroup') / name
        if path.exists():
            snapshot[name] = path.read_text().strip()
    try:
        snapshot['processes'] = subprocess.check_output(
            ['ps', '-eo', 'pid,ppid,comm,rss,pcpu,etimes', '--sort=-rss'],
            text=True).splitlines()[:9]
    except (OSError, subprocess.CalledProcessError):
        snapshot['processes'] = 'unavailable'
    line = json.dumps(snapshot)
    with (out / 'resource-health.jsonl').open('a') as stream:
        stream.write(line + '\n')
    print('Resource snapshot: ' + line, flush=True)

resource_snapshot()
while True:
    try:
        result.wait(timeout=15)
    except subprocess.TimeoutExpired:
        pass
    full_log = out / 'compiler-full.log'
    if full_log.exists():
        with full_log.open('rb') as stream:
            stream.seek(offset)
            chunk = stream.read()
            offset = stream.tell()
        if chunk:
            print(chunk.decode('utf-8', errors='replace'), end='', flush=True)
    now = time.monotonic()
    if result.returncode is None and now - last_heartbeat >= 60:
        print(f'Exact checker still running ({int(now - started)} seconds); '
              'no proof verdict yet.', flush=True)
        resource_snapshot()
        last_heartbeat = now
    if result.returncode is not None:
        break
if (out / 'verdict.json').exists():
    verdict = json.loads((out / 'verdict.json').read_text())
    print(json.dumps(verdict, indent=2), flush=True)
    (out / 'compiler.log').write_text(verdict.get('log', '') + '\n')
raise SystemExit(result.returncode)
