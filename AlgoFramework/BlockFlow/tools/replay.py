#!/usr/bin/env python3
"""Rebuild a task file by replaying the write/edit tool calls of the task's latest OpenCode
session (from the OpenCode database) on top of a starting file.

Usage: replay.py <Id> <relative/file.lean> <start-file> <out-file>
"""
import json, sqlite3, sys
from pathlib import Path

tid, rel, start, out = sys.argv[1:5]
db = Path.home() / ".local/share/opencode/opencode.db"
c = sqlite3.connect(f"file:{db}?mode=ro", uri=True)
wt = str(Path(__file__).resolve().parents[3].parent / "formalgo-wt" / tid)
sid = c.execute("select id from session_v2 where directory=? order by time_created desc limit 1",
                (wt,)).fetchone()[0]
text = Path(start).read_text()
applied = failed = 0
rows = c.execute("select data from session_part where session_id=? and type='tool' "
                 "order by time_created, ordinal", (sid,)).fetchall()
for (data,) in rows:
    d = json.loads(data)
    tool = d.get("tool") or d.get("name")
    st = d.get("state", {})
    if st.get("status") != "completed":
        continue
    inp = st.get("input", {})
    path = inp.get("filePath") or inp.get("path") or ""
    if not path.endswith(rel):
        continue
    if tool == "write":
        text = inp["content"]
        applied += 1
    elif tool == "edit":
        old, new = inp.get("oldString", ""), inp.get("newString", "")
        if old in text:
            text = text.replace(old, new) if inp.get("replaceAll") else text.replace(old, new, 1)
            applied += 1
        else:
            failed += 1
    elif tool == "multiedit":
        for e in inp.get("edits", []):
            old, new = e.get("oldString", ""), e.get("newString", "")
            if old in text:
                text = text.replace(old, new) if e.get("replaceAll") else text.replace(old, new, 1)
                applied += 1
            else:
                failed += 1
Path(out).write_text(text)
print(f"{tid}: session {sid}, applied {applied}, failed {failed}, lines {text.count(chr(10))}, "
      f"sorry {text.count('sorry')}")
