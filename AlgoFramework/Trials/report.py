"""First submissions only. Mechanical success requires a separate review for scope."""
from datetime import datetime
import sys
from pathlib import Path
import re
root = Path(__file__).resolve().parent
print('| Client | Agent | To submission | Lean | Lines | Errors | First check |')
print('| --- | --- | ---: | ---: | ---: | ---: | --- |')
for row in (root / ("followup.tsv" if "--followup" in sys.argv else "starts.tsv")).read_text().splitlines():
    name, agent, begin = row.split('\t')
    d = root / 'logs' / name
    if not (d/'status').is_file():
        print(f'| {name} | {agent} | | | | | Pending |')
        continue
    sub, end = (datetime.fromisoformat((d/p).read_text().strip().replace("Z","+00:00"))
                for p in ('submitted','finished'))
    start = datetime.fromisoformat(f'{sub.date()}T{begin}+00:00')
    src = (d/'first.lean.txt').read_text()
    out = (d/'output').read_text()
    lines = len(src.splitlines())
    errors = len(re.findall(r': error(?:\(|:)',out))
    outcome = 'Passed' if (d/'status').read_text().strip() == '0' else 'Failed'
    if re.search(r'\b(sorry|axiom|admit|native_decide|unsafe|implemented_by)\b',src):
        outcome += ' (inspect)'
    print(f'| {name} | {agent} | {int((sub-start).total_seconds())} s | '
          f'{int((end-sub).total_seconds())} s | {lines} | {errors} | {outcome} |')
