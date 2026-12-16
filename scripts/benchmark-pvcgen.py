#!/usr/bin/env python3
"""Run one tactic on every North Star statement. Invoke through lake env python3."""

import argparse
import csv
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory


TIERS = Path("VCVioTest/ProgramLogic/NorthStar")
DECL = re.compile(r"^((?:example|theorem)\b.*?:= by)\n", re.M | re.S)
IMPORT = re.compile(r"^(?:public )?(?:meta )?import .*?$", re.M)
ROUTES = ("support", "triple", "pointwise", "lower", "compute", "programs")
MODES = ("auto", "surface", "complete", "raw", "bridge", "exact", "pointwise-finish", "normalized", *ROUTES)

# The wrapper delegates to Lean's own elaborator, including when the tactic fails.
HARNESS = r"""
meta import VCVio.ProgramLogic.Tactics.Unary.Pvcgen
meta section
open Lean Elab Tactic Meta OracleComp.ProgramLogic.Pvcgen
def probeLine : TacticM Nat := do
  return ((← getFileMap).toPosition ((← getRef).getPos?.getD 0)).line

@[tactic Lean.Parser.Tactic.vcgen] public def probeCore : Tactic := fun stx => do
  let start ← IO.getNumHeartbeats
  try Lean.Elab.Tactic.VCGen.elabVCGen stx
  finally IO.println s!"CORE\t{← probeLine}\t{(← IO.getNumHeartbeats) - start}"

elab "probeRoute" : tactic => do
  let line ← probeLine
  let start ← IO.getNumHeartbeats
  try
    %ACTION%
    let stop ← IO.getNumHeartbeats
    let goals ← getUnsolvedGoals
    let tag := %TAG%
    IO.println s!"CASE\t{line}\t{tag}\t{goals.length}\t{stop - start}"
  catch e =>
    IO.println s!"ERR\t{line}"
    throw e
end
"""
BRIDGE = """evalTactic (← `(tactic| first
          | rw [← OracleComp.ProgramLogic.triple_propInd_self_iff_prEvent_eq_one]
          | rw [← OracleComp.ProgramLogic.triple_propInd_self_iff_le_prEvent]
          | refine (OracleComp.Necessary.wp_iff_forall_support _ _).mp ?_
          | skip))"""


def harness(mode):
    tag = 'if goals.isEmpty then "closed" else "left"'
    extra = ""
    if mode == "auto":
        action = "let result ← run none none #[]"
        tag = '(result[0]?.join).getD "left"'
    elif mode == "surface":
        action = "withoutRecover do evalTactic (← `(tactic| pvcgen))"
    elif mode in ROUTES:
        action = f"withoutRecover do discard <| run (some .{mode}) none #[]"
    else:
        scope = "open scoped OracleComp.Lower"
        if mode in ("pointwise-finish", "normalized"):
            scope += " OracleComp.Lower.Pointwise"
        scope = "" if mode == "raw" else scope + " in "
        finish = "" if mode in ("raw", "bridge") else " with finish"
        action = "withoutRecover do\n        "
        if mode != "raw":
            action += BRIDGE + "\n        "
        step = f"{scope}set_option experimental.vcgen true in vcgen{finish}"
        action += f"evalTactic (← `(tactic| ({step})))"
        if mode == "normalized":
            extra = ("\nattribute [local vcgen_simp] Lean.Order.rel_eq_le "
                     "OracleComp.ProgramLogic.propInd_true "
                     "OracleComp.ProgramLogic.propInd_false Bool.or_true\n")
    return HARNESS.replace("%ACTION%", action).replace("%TAG%", tag) + extra


def complete(source, directory):
    """Count whole declarations without charging proofs for their negative controls."""
    data = re.sub(r"^  fail_if_success .*\n", "", source.read_text(), flags=re.M)
    # A doc comment binds to the declaration and cannot precede a counting command.
    data = re.sub(r"/--.*?-/", "", data, flags=re.S)
    data, count = re.subn(r"^(example|theorem)\b", r"#count_heartbeats in\n\1", data, flags=re.M)
    path = directory / source.name
    path.write_text(data)
    result = subprocess.run(["lean", str(path)], stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, text=True)
    if result.returncode:
        sys.exit(result.stdout)
    costs = re.findall(r"^Used (\d+) heartbeats", result.stdout, re.M)
    if len(costs) != count or count != len(DECL.findall(data)):
        raise ValueError(f"{source}: expected a cost for every proof")
    for index, cost in enumerate(costs, 1):
        yield (source.stem, index, "complete", "closed", 0, int(cost), "", "")


def measure(source, mode, directory):
    if mode == "complete":
        yield from complete(source, directory)
        return
    data = source.read_text()
    end = list(IMPORT.finditer(data))[-1].end()
    data = data[:end] + harness(mode) + data[end:]
    # Backtrack on success too. The original proof still has to typecheck.
    data, count = DECL.subn(r"\1\n  try (probeRoute; fail)\n", data)
    if count != len(re.findall(r"^(?:example|theorem)\b", data, re.M)):
        raise ValueError(f"{source}: expected a tactic proof for each statement")
    path = directory / source.name
    path.write_text(data)
    result = subprocess.run(["lean", str(path)], stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, text=True)
    if result.returncode:
        sys.exit(result.stdout)
    records = {}
    core = {}
    for line in result.stdout.splitlines():
        kind, *fields = line.split("\t")
        if kind == "CORE":
            core.setdefault(int(fields[0]), []).append(int(fields[1]))
        elif kind in ("CASE", "ERR"):
            n = int(fields[0])
            if n in records:
                raise ValueError(f"{source}:{n}: duplicate probe")
            if kind == "ERR":
                records[n] = ("error", "", "")
            else:
                records[n] = (fields[1], int(fields[2]), int(fields[3]) / 1000)
    probes = [i for i, line in enumerate(data.splitlines(), 1)
              if line == "  try (probeRoute; fail)"]
    if len(probes) != count or set(probes) != set(records):
        raise ValueError(f"{source}: missing or unexpected probe")
    for index, n in enumerate(probes, 1):
        calls = core.get(n, [])
        yield (source.stem, index, mode, *records[n], len(calls), sum(calls) / 1000)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=MODES, nargs="?", default="auto")
    parser.add_argument("tiers", nargs="*", help="file stems, default all tiers")
    args = parser.parse_args()
    files = sorted(TIERS.glob("*.lean"))
    if not files:
        parser.error("run from the VCVio checkout")
    if args.tiers:
        if missing := set(args.tiers) - {f.stem for f in files}:
            parser.error(f"unknown tiers: {sorted(missing)}")
        files = [f for f in files if f.stem in args.tiers]
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(("tier", "statement", "mode", "result", "remaining", "heartbeats",
                     "core_calls", "core_heartbeats"))
    with TemporaryDirectory() as tmp:
        for source in files:
            writer.writerows(measure(source, args.mode, Path(tmp)))


if __name__ == "__main__":
    main()
