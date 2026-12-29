#!/usr/bin/env python3
"""Show the live OpenCode session of a task: tokens, cost and the last N parts.
Usage: peek.py <Id> [N]"""
import json, sqlite3, sys
from pathlib import Path
tid = sys.argv[1]; n = int(sys.argv[2]) if len(sys.argv) > 2 else 12
db = Path.home() / ".local/share/opencode/opencode.db"
c = sqlite3.connect(f"file:{db}?mode=ro", uri=True)
wt = str(Path(__file__).resolve().parents[3].parent / "formalgo-wt" / tid)
row = c.execute("select id, cost, tokens_input, tokens_output, tokens_reasoning, tokens_cache_read, time_updated "
                "from session_v2 where directory=? order by time_created desc limit 1", (wt,)).fetchone()
if not row:
    sys.exit("no session")
sid = row[0]
print(f"session {sid} cost=${row[1]} in={row[2]} out={row[3]} reason={row[4]} cache={row[5]}")
parts = c.execute("select type, data from session_part where session_id=? order by time_created desc, ordinal desc limit ?",
                  (sid, n)).fetchall()
for typ, data in reversed(parts):
    try:
        d = json.loads(data)
    except Exception:
        d = {"raw": str(data)[:300]}
    if typ == "text":
        print(f"[text] {str(d.get('text',''))[:500]}")
    elif typ == "tool":
        st = d.get("state", {})
        inp = json.dumps(st.get("input", d.get("input", {})))[:300]
        out = str(st.get("output", ""))[:400]
        print(f"[tool {d.get('tool')}] {st.get('status')} in={inp}\n   out={out}")
    elif typ in ("reasoning",):
        print(f"[reasoning] {str(d.get('text',''))[:300]}")
    else:
        print(f"[{typ}] {json.dumps(d)[:200]}")
