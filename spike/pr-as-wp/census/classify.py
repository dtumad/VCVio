#!/usr/bin/env python3
import json, re, sys
from collections import Counter, defaultdict
WP = re.compile(r"\bwp\b|wp⟦|\bTriple\b|⦃|Std\.WP|𝟙⟦|propInd|\bwpFold\b")
MEAS = re.compile(r"𝒟\[|\bevalDist\b|∫⁻|lintegral|\.toMeasure|\bMeasure\b|\bdefect\b")
STRUCT = re.compile(r"_(bind|map|pure|seq|seqLeft|seqRight|ite|dite|congr|mono|comp|const|true|"
                    r"false|not|and|or|eq_one|eq_zero|le_one|pos|ne_zero|liftM|lift|monadLift|"
                    r"failure|guard|run|mk|bot|top|id|swap|prod|pair|add|sub|mul)(_|$)")
CORE = ("PolyFun/Control/Monad/Measure", "PolyFun/PFunctor/Free/Measure", "VCVio/EvalDist",
        "VCVio/OracleComp/EvalDist", "VCVio/ProgramLogic", "ToMathlib")
def area(repo, f):
    if repo == "ArkLib": return "ArkLib"
    return "core" if f.startswith(CORE) else "application"
rows = []
for repo in ["PolyFun", "VCVio", "ArkLib"]:
    for l in open(f"{repo.lower()}.jsonl"):
        d = json.loads(l)
        s = d["stmt"].split(None, 2)[-1] if d["stmt"] else ""
        cls = ("wp-bridge" if WP.search(s) else "measure-bridge" if MEAS.search(s)
               else "event-only")
        if cls == "event-only":
            cls = "event-structural" if STRUCT.search(d["name"].split(".")[-1]) else "event-other"
        rows.append((repo, area(repo, d["file"]), d["kind"], cls, d["name"], d["file"]))
c = Counter((r[0], r[1], r[3]) for r in rows if r[2] in ("theorem", "lemma"))
for k in sorted(c): print(k, c[k])
print()
defs = [r for r in rows if r[2] in ("def", "abbrev")]
print("defs/abbrevs mentioning events:", Counter((r[0], r[1]) for r in defs))
json.dump(rows, open("classified.json", "w"))
