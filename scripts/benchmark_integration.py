#!/usr/bin/env python3
"""Probe the same proof state across implementations. Run with lake env python3."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import csv
import re
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ARK = '760dfae56c817f0eec1ea5498816969171e91e4e'
IMPORT = re.compile(r'^(?:public )?(?:meta )?import .*?$', re.M)
DECL = re.compile(r'^((?:example|theorem)\b.*?:= by)\n', re.S | re.M)
SITE = re.compile(r'^(  )(all_goals )?pvcgen(?: compute)?$', re.M)

HARNESS = r"""
public import PolyFunTactic
public meta import PolyFunTactic

set_option experimental.vcgen true

meta section
open Lean Elab Tactic

private def sampleStep (name : String) (s : TSyntax `tactic) : TacticM Unit := do
  let state ← saveState
  let line := ((← getFileMap).toPosition ((← getRef).getPos?.getD 0)).line
  let start ← IO.getNumHeartbeats
  try
    withoutRecover do evalTactic s
    let cost := (← IO.getNumHeartbeats) - start
    let gs ← getUnsolvedGoals
    let goals ← gs.mapM fun g => do return (← Meta.ppGoal g).pretty
    IO.println s!"RESULT\t{line}\t{name}\t{gs.length}\t{cost}\t{hash goals}"
  catch _ =>
    IO.println s!"RESULT\t{line}\t{name}\terror\t\t"
  finally
    state.restore

elab "compareSteps" : tactic => do
  let call ← `(tactic| pvcgen)
  let replay ← PolyFun.Pvcgen.expand call
  sampleStep "split" call
  sampleStep "replay" replay
  sampleStep "combined" (← `(tactic| first | pvcgen | simp only [wp_eval]))
  sampleStep "core" (← `(tactic| vcgen))
  sampleStep "bridge" (← `(tactic| (simp only [wp_goal]; vcgen -errorOnMissingSpec)))
  sampleStep "exact" (← `(tactic| simp only [wp_eval]))
  sampleStep "evalSimp" (← `(tactic| simp [wp_eval]))
  sampleStep "normalized" (← `(tactic| (pvcgen <;> simp [wp_norm])))
  sampleStep "combinedReplay" (← `(tactic| first | $replay:tactic | simp only [wp_eval]))
  sampleStep "arithmetic" (← `(tactic| simp [wp_eval, pvcgen_finish]))
  sampleStep "simp" (← `(tactic| simp))
end
"""


def git(*args):
    return subprocess.check_output(['git', *args], text=True)


def inputs(corpus, directory):
    if corpus == 'ark':
        for path in git('diff', '--name-only', ARK + '^', ARK).splitlines():
            base = directory / 'base'
            change = directory / 'change'
            base.write_text(git('show', ARK + '^:' + path))
            change.write_text(git('show', ARK + ':' + path))
            merged = git('merge-file', '-p', path, str(base), str(change))
            # The generated files are observations. No incomplete proof is accepted as a success.
            yield path, SITE.sub(r'\1\2compareSteps', merged), False
    elif corpus == 'vcvio':
        for path in sorted(Path('VCVioTest/ProgramLogic/NorthStar').glob('*.lean')):
            yield str(path), DECL.sub(r'\1\n  compareSteps\n', path.read_text()), True
    elif corpus == 'polyfun':
        path = Path('PolyFunTest/Do/Pvcgen.lean')
        data = path.read_text()
        # Use the ordinary positive examples, excluding the message and negative controls.
        data = re.sub(r'/-- info: Try this:.*?#guard_msgs in\n', '', data, flags=re.S)
        data = re.sub(r'^(  pvcgen.*)$', r'  compareSteps\n\1', data, flags=re.M)
        yield str(path), data, True


def measure(item, directory):
    name, data, complete = item
    end = list(IMPORT.finditer(data))[-1].end()
    header = HARNESS
    if not re.search(r"^module$", data, re.M):
        header = header.replace("public meta import PolyFunTactic", "").replace("public ", "")
    if name.startswith("PolyFunTest/"):
        header = header.replace(", pvcgen_finish", ", wp_norm")
    source = data[:end] + header + data[end:]
    path = directory / name.replace('/', '_')
    path.write_text(source)
    run = subprocess.run(['lean', str(path)], text=True, stdout=subprocess.PIPE,
                         stderr=subprocess.STDOUT, timeout=300)
    lines = [i for i, line in enumerate(source.splitlines(), 1)
             if line.strip() in ('compareSteps', 'all_goals compareSteps')]
    results = {}
    counts = {}
    for line in run.stdout.splitlines():
        if not line.startswith('RESULT\t'):
            continue
        _, pos, mode, goals, cost, fingerprint = line.split('\t')
        if mode == 'split':
            counts[int(pos)] = counts.get(int(pos), 0) + 1
        key = (int(pos), counts[int(pos)], mode)
        if key in results:
            raise ValueError(f'{name}: duplicate result {key}')
        results[key] = goals, cost, fingerprint
    incomplete = not lines or set(lines) != set(counts) or len(results) != 11 * sum(counts.values())
    if (complete and run.returncode) or incomplete:
        print(name, len(results), lines, file=sys.stderr)
        print('\n'.join(x for x in run.stdout.splitlines() if 'error' in x)[:1500], file=sys.stderr)
        raise ValueError(name)
    return [(name, i, goal, mode, *results[line, goal, mode]) for i, line in enumerate(lines, 1)
            for goal in range(1, counts[line] + 1)
            for mode in ('split', 'replay', 'combined', 'core', 'bridge', 'exact', 'simp',
                         'evalSimp', 'normalized', 'combinedReplay', 'arithmetic')]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('corpus', choices=['ark', 'vcvio', 'polyfun'])
    args = parser.parse_args()
    with TemporaryDirectory() as tmp, ThreadPoolExecutor(3) as pool:
        root = Path(tmp)
        rows = list(pool.map(lambda item: measure(item, root), list(inputs(args.corpus, root))))
        out = csv.writer(sys.stdout, lineterminator='\n')
        out.writerow(['file', 'site', 'goal', 'mode', 'goals', 'raw_heartbeats', 'goal_hash'])
        out.writerows(row for group in rows for row in group)


if __name__ == '__main__':
    main()
