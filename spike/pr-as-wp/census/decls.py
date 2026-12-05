#!/usr/bin/env python3
"""Census of declarations whose statement mentions an event (`prEvent` or `Pr{`).

Usage: decls.py <repo> <ref> <root>... > out.jsonl
Reads blobs at <ref> (not the working tree). One JSON line per theorem/lemma/def whose
statement (text up to the top-level `:=`) mentions an event.
"""
import json, re, subprocess, sys
repo, ref, roots = sys.argv[1], sys.argv[2], sys.argv[3:]
files = subprocess.run(["git", "-C", repo, "ls-tree", "-r", "--name-only", ref, "--"] + roots,
                       capture_output=True, text=True).stdout.split()
files = [f for f in files if f.endswith(".lean")]
cat = subprocess.Popen(["git", "-C", repo, "cat-file", "--batch"], stdin=subprocess.PIPE,
                       stdout=subprocess.PIPE)
def blob(path):
    cat.stdin.write(f"{ref}:{path}\n".encode()); cat.stdin.flush()
    hdr = cat.stdout.readline().split()
    n = int(hdr[2]); data = cat.stdout.read(n); cat.stdout.read(1)
    return data.decode(errors="replace")
START = re.compile(r"^(?:@\[[^\n]*\]\s*)?(?:(?:private|protected|noncomputable|nonrec)\s+)*"
                   r"(theorem|lemma|def|abbrev)\s+(\S+)", re.M)
EVENT = re.compile(r"prEvent\b|Pr\{")
def statement(text, i):
    # from i to first ':=' (or ' where' / '\n  |') at bracket depth 0
    depth = 0; j = i
    while j < len(text):
        c = text[j]
        if c in "([{⟨⦃": depth += 1
        elif c in ")]}⟩⦄": depth -= 1
        elif depth <= 0 and text.startswith(":=", j): return text[i:j]
        elif depth <= 0 and text.startswith("\n\n", j): return text[i:j]
        j += 1
    return text[i:j]
def proof(text, i):
    m = START.search(text, i + 1)
    return text[i: m.start() if m else len(text)]
for f in files:
    t = blob(f)
    for m in START.finditer(t):
        st = statement(t, m.start())
        if EVENT.search(st):
            print(json.dumps({"file": f, "kind": m.group(1), "name": m.group(2),
                              "stmt": st, "line": t.count("\n", 0, m.start()) + 1,
                              "body": proof(t, m.start())[len(st):][:4000]}, ensure_ascii=False))
