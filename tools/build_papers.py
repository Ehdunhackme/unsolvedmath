"""Build the eight mathematical notes with an existing pdfLaTeX installation.

No packages are installed, shell escape is disabled, and build byproducts stay
in ignored work/. Run from any directory with: python tools/build_papers.py.
"""
from pathlib import Path
import argparse
import json
import re
import shutil
import subprocess
import time

ROOT = Path(__file__).resolve().parents[1]
parser = argparse.ArgumentParser()
parser.add_argument('--only', help='Build one paper directory by name')
args = parser.parse_args()
records = []
for project in sorted((ROOT / 'papers').glob('[0-9][0-9]-*')):
    if args.only and project.name != args.only:
        continue
    if not (project / 'main.tex').exists():
        continue
    output = ROOT / 'work/papers-build' / project.name
    output.mkdir(parents=True, exist_ok=True)
    started = time.monotonic()
    for pass_number in (1, 2):
        command = ['pdflatex', '-disable-installer', '-disable-write18',
                   '-interaction=nonstopmode', '-halt-on-error', '-file-line-error',
                   '-output-directory=' + str(output), 'main.tex']
        result = subprocess.run(command, cwd=project, capture_output=True)
        (output / f'pass{pass_number}.txt').write_bytes(result.stdout + result.stderr)
        if result.returncode:
            raise SystemExit((result.stdout + result.stderr).decode(errors='replace')[-2500:])
    shutil.copyfile(output / 'main.pdf', project / 'paper.pdf')
    log = (output / 'main.log').read_text(encoding='utf-8', errors='replace')
    diagnostics = re.findall(r'(?:Overfull|Underfull) \\[hv]box[^\n]*', log)
    record = {'paper': project.name, 'seconds': round(time.monotonic() - started, 2),
              'overfull_boxes': log.count('Overfull'),
              'undefined_references': 'undefined references' in log or 'undefined citations' in log,
              'duplicate_labels': 'multiply-defined labels' in log,
              'layout_diagnostics': diagnostics}
    records.append(record)
    print(json.dumps(record), flush=True)
(ROOT / 'work/papers-build/compile-results.json').write_text(
    json.dumps(records, indent=2) + '\n', encoding='utf-8')
if any(row['overfull_boxes'] or row['undefined_references'] or row['duplicate_labels'] for row in records):
    raise SystemExit('Paper build requires repair: overflow, unresolved references or duplicate labels.')
