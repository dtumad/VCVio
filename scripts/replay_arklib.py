#!/usr/bin/env python3
"""Recheck the successful simplifications from an ArkLib probe in complete source files."""

import argparse
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor
import csv
from difflib import SequenceMatcher, unified_diff
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

from benchmark_integration import inputs

STEPS = {'simp': 'simp', 'evalSimp': 'simp [wp_eval]',
         'arithmetic': 'simp [wp_eval, pvcgen_finish]'}


def select(path, plain):
    goals = defaultdict(lambda: defaultdict(list))
    with open(path) as data:
        for row in csv.DictReader(data):
            goals[row['file'], int(row['site'])][row['mode']].append(row['goals'])
    return {key: next((step for mode, step in STEPS.items()
                       if (not plain or mode == 'simp') and modes[mode]
                       and set(modes[mode]) == {'0'}), None)
            for key, modes in goals.items()}


def check(item, directory, steps):
    name, merged, _ = item
    old = Path(name).read_text().splitlines(True)
    new = merged.splitlines(True)
    calls = []
    positions = [i for i, line in enumerate(new) if line.strip() in
                 ('compareSteps', 'all_goals compareSteps')]
    changes = SequenceMatcher(None, old, new, autojunk=False).get_opcodes()
    for site, i in reversed(list(enumerate(positions, 1))):
        step = steps[name, site]
        if step:
            new[i] = new[i].replace('compareSteps', step)
            calls.append(site)
        else:
            # Keep the existing proof of another declaration in a mixed file.
            _, a, b, c, d = next(op for op in changes if op[3] <= i < op[4])
            new[c:d] = old[a:b]
    if not calls:
        return ''
    direct = ''.join(new).replace('import VCVio.ProgramLogic.Tactics.Unary.Pvcgen',
                                  'import VCVio.ProgramLogic.Tactics.Unary.Evaluation')
    if all(steps[name, site] == 'simp' for site in calls):
        direct = direct.replace('import VCVio.ProgramLogic.Tactics.Unary.Evaluation\n', '')
    source = directory / name.replace('/', '_')
    source.write_text(direct)
    run = subprocess.run(['lean', str(source)], text=True, stdout=subprocess.PIPE,
                         stderr=subprocess.STDOUT, timeout=300)
    if run.returncode:
        raise ValueError(run.stdout[:2000])
    for warning in re.findall(r'^.*?warning:.*$', run.stdout, re.M):
        print(warning, file=sys.stderr)
    print(name, len(calls), file=sys.stderr)
    return ''.join(unified_diff(old, direct.splitlines(True), 'a/' + name, 'b/' + name))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('csv')
    parser.add_argument('--plain', action='store_true', help='Only replay default simp proofs')
    args = parser.parse_args()
    steps = select(args.csv, args.plain)
    with TemporaryDirectory() as tmp, ThreadPoolExecutor(3) as pool:
        root = Path(tmp)
        files = list(inputs('ark', root))
        patches = pool.map(lambda item: check(item, root, steps), files)
        sys.stdout.write(''.join(patches))


if __name__ == '__main__':
    main()
