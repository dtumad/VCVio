#!/usr/bin/env python3
"""Join timing.tsv with each example's text: which tactic it uses, whether it has an event."""
import csv, re, sys
from pathlib import Path
from collections import Counter, defaultdict
rows = list(csv.DictReader(open(".lake/spike/timing.tsv"), delimiter="\t"))
V = Path(".lake/spike/variants")
blocks = {}
for mod in {r["module"] for r in rows}:
    lines = (V / f"{mod.replace('.', '_')}_pr.lean").read_text().split("\n")
    starts = [i for i, l in enumerate(lines) if l == "#count_heartbeats in"]
    for n, s in enumerate(starts):
        e = starts[n + 1] if n + 1 < len(starts) else len(lines)
        blocks[(mod, n)] = "\n".join(lines[s + 1:e])
out = []
for r in rows:
    b = blocks[(r["module"], int(r["n"]))]
    tac = ("pvcgen" if "pvcgen" in b else "vcstep" if re.search(r"\bvc(step|gen)\b|rvcstep", b)
           else "other")
    ev = "Pr{" in b
    a = not r["pr_error"]; w = not r["prw_error"]
    out.append(dict(r, tac=tac, event=ev, pr_ok=a, prw_ok=w))
c = Counter((o["tac"], o["event"], o["pr_ok"], o["prw_ok"]) for o in out)
for k, v in sorted(c.items()): print(k, v)
print()
sel = [o for o in out if o["tac"] == "pvcgen" and o["event"] and o["pr_ok"] and o["prw_ok"]]
pr = sum(int(o["pr_beats"]) for o in sel); prw = sum(int(o["prw_beats"]) for o in sel)
print(f"pvcgen event examples closed in both forms: {len(sel)}; heartbeats Pr {pr}, PrW {prw}, "
      f"ratio {prw/pr:.3f}")
ratios = sorted(int(o["prw_beats"]) / int(o["pr_beats"]) for o in sel if int(o["pr_beats"]) > 0)
print("per-example ratio min/median/max", f"{ratios[0]:.2f}", f"{ratios[len(ratios)//2]:.2f}",
      f"{ratios[-1]:.2f}")
bym = defaultdict(lambda: [0, 0, 0])
for o in sel:
    m = bym[o["module"]]; m[0] += 1; m[1] += int(o["pr_beats"]); m[2] += int(o["prw_beats"])
for k, (n, a, b) in sorted(bym.items()): print(f"  {k}: {n} ex, {a} -> {b} ({b/a:.2f})")
print("\npvcgen event examples closed only in the Pr form:")
for o in out:
    if o["tac"] == "pvcgen" and o["event"] and o["pr_ok"] and not o["prw_ok"]:
        print(" ", o["module"].split(".")[-1], o["n"], "|", o["statement"][:70], "|",
              o["prw_error"][:110])
