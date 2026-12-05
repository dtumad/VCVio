#!/usr/bin/env python3
"""Heartbeats of each top-level example, with events written `Pr{…}` and `PrW{…}`.

Usage: timeit.py <out.tsv> <module>...

For each test module, two variants are elaborated with the module's lake setup file: the source
as it is, and the source with every `Pr{` replaced by `PrW{` and the prototype module imported.
`count_heartbeats in` is put before every `example`, `theorem` and `lemma`. Run from the package
root after `lake build` of the modules and of the prototype.
"""
import json
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path.cwd()
LEAN = Path.home() / ".elan/toolchains/leanprover--lean4---v4.36.0/bin/lean"
PROTO = "VCVio.ProgramLogic.Unary.WP.PrWP"
SPIKE = ROOT / ".lake/spike/variants"
SPIKE.mkdir(parents=True, exist_ok=True)


def setup_of(mod):
    return json.load(open(ROOT / ".lake/build/ir" / (mod.replace(".", "/") + ".setup.json")))


def instrument(src):
    lines = src.split("\n")
    out, starts = [], []
    i = 0
    decl = re.compile(r"^(example|theorem|lemma)\b")
    # Indices where a declaration (with its docstring and attributes) begins.
    begin = set()
    for j, l in enumerate(lines):
        if decl.match(l):
            k = j
            while k > 0 and lines[k - 1].startswith("@["):
                k -= 1
            if k > 0 and lines[k - 1].rstrip().endswith("-/"):
                d = k - 1
                while d > 0 and not lines[d].lstrip().startswith("/--"):
                    d -= 1
                if lines[d].lstrip().startswith("/--"):
                    k = d
            begin.add(k)
    for j, l in enumerate(lines):
        if j in begin:
            out.append("#count_heartbeats in")
            starts.append(len(out) + 1)  # 1-based line of the declaration's first line
        out.append(l)
    return "\n".join(out), starts


def run(mod, variant):
    src = (ROOT / (mod.replace(".", "/") + ".lean")).read_text()
    setup = setup_of(mod)
    if variant == "prw":
        # `PrW{` is one column wider than `Pr{`: shift the continuation lines of a multi-line
        # event sequence so that its items stay aligned.
        out, shift = [], False
        for l in src.split("\n"):
            if shift:
                l = " " + l
            if "Pr{" in l:
                tail = l[l.rindex("Pr{"):]
                shift = "}[" not in tail
            elif shift and "}[" in l:
                shift = False
            out.append(l.replace("Pr{", "PrW{"))
        src = "\n".join(out)
        src = re.sub(r"^(public import VCVio\.ProgramLogic\.Tactics)$",
                     r"\1\npublic import " + PROTO, src, count=1, flags=re.M)
        proto = setup_of(PROTO)
        setup["importArts"].update(proto["importArts"])
        base = ROOT / ".lake/build/lib/lean" / PROTO.replace(".", "/")
        setup["importArts"][PROTO] = [[str(base) + ".olean", str(base) + ".olean.server"],
                                      [str(base) + ".ir.sig", str(base) + ".ir"]]
    # `count_heartbeats` is Mathlib's; the test modules import it only privately, if at all.
    src = re.sub(r"^(public import [^\n]*)$", r"\1\nimport Mathlib.Util.CountHeartbeats", src,
                 count=1, flags=re.M)
    text, starts = instrument(src)
    f = SPIKE / f"{mod.replace('.', '_')}_{variant}.lean"
    f.write_text(text)
    sj = SPIKE / f"{mod.replace('.', '_')}_{variant}.setup.json"
    sj.write_text(json.dumps(setup))
    r = subprocess.run([str(LEAN), str(f), "--setup", str(sj), "--json"],
                       capture_output=True, text=True, cwd=ROOT)
    beats, errs = {}, {}
    for l in r.stdout.splitlines():
        if not l.startswith("{"):
            continue
        m = json.loads(l)
        line = m["pos"]["line"]
        owner = max((s for s in starts if s <= line + 1), default=None)
        hb = re.search(r"Used (\d+) heartbeats", m.get("data", ""))
        if hb and owner is not None:
            beats[owner] = int(hb.group(1))
        elif m.get("severity") == "error" and owner is not None:
            errs.setdefault(owner, m.get("data", "")[:200].replace("\n", " "))
    lines = text.split("\n")
    return [(s, lines[s - 1].strip()[:90], beats.get(s), errs.get(s)) for s in starts]


out = open(sys.argv[1], "w")
out.write("module\tn\tstatement\tpr_beats\tprw_beats\tpr_error\tprw_error\n")
for mod in sys.argv[2:]:
    a, b = run(mod, "pr"), run(mod, "prw")
    for n, (x, y) in enumerate(zip(a, b)):
        out.write(f"{mod}\t{n}\t{x[1]}\t{x[2]}\t{y[2]}\t{x[3] or ''}\t{y[3] or ''}\n")
    out.flush()
    print(mod, flush=True)
