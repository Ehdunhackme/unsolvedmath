"""Kernel-check a standalone development file, without claiming a site result."""
import hashlib
import json
import os
import re
import subprocess
import time
from pathlib import Path

root = Path(os.environ['GITHUB_WORKSPACE']).resolve()
relative = os.environ['EXPERIMENT_SOURCE']
if not re.fullmatch(r'experiments/[A-Za-z0-9_./-]+\.lean', relative):
    raise SystemExit('Invalid experiment source')
source = (root / relative).resolve()
if not source.is_relative_to(root / 'experiments') or not source.is_file():
    raise SystemExit('Experiment must be a saved file under experiments/')
fc = Path(os.environ['RUNNER_TEMP']) / 'fc'
out = Path(os.environ['RUNNER_TEMP']) / 'experiment-receipt'
out.mkdir(exist_ok=True)
log = out / 'compiler.log'
started = time.monotonic()
with log.open('wb') as handle:
    result = subprocess.run(
        ['timeout', '1800', 'lake', 'env', 'lean', '-j1', '-M6500', str(source)],
        cwd=fc, stdout=handle, stderr=subprocess.STDOUT,
    )
output = log.read_text(errors='replace')
audits = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", output, re.S)
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
parsed = {name: [a.strip() for a in axioms.split(',') if a.strip()] for name, axioms in audits}
good = result.returncode == 0 and bool(parsed) and all(set(a) <= allowed for a in parsed.values())
def head(path):
    return subprocess.check_output(['git', '-C', str(path), 'rev-parse', 'HEAD'], text=True).strip()
receipt = {
    'status': 'kernel_verified_experiment' if good else 'experiment_not_verified',
    'official_site_checker': False,
    'counted_for_ten': False,
    'source': relative,
    'source_sha256': hashlib.sha256(source.read_bytes()).hexdigest(),
    'repository_commit': os.environ['GITHUB_SHA'],
    'formal_conjectures_commit': head(fc),
    'mathlib_commit': head(fc / '.lake/packages/mathlib'),
    'exit_code': result.returncode,
    'elapsed_seconds': time.monotonic() - started,
    'printed_axiom_audits': parsed,
    'run_url': f"https://github.com/{os.environ['GITHUB_REPOSITORY']}/actions/runs/{os.environ['GITHUB_RUN_ID']}",
}
(out / 'receipt.json').write_text(json.dumps(receipt, indent=2) + '\n')
print(output[-6000:])
print(json.dumps(receipt, indent=2))
raise SystemExit(0 if good else 1)
