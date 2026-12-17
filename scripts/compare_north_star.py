#!/usr/bin/env python3
"""Compare the checked-in proofs and the complete-mode measurements for two VCVio trees."""

import argparse
import csv
from pathlib import Path
import re
import sys

ROOT = Path('VCVioTest/ProgramLogic/NorthStar')
DECL = re.compile(r'^((?:example|theorem)\b.*?:= by)\n((?:[^\n]+\n)+)', re.M | re.S)


def proofs(path):
    source = path.read_text()
    blocks = list(DECL.finditer(source))
    if len(blocks) != len(re.findall(r'^(?:example|theorem)\b', source, re.M)):
        raise ValueError(f'Unrecognized declaration in {path}')
    for block in blocks:
        lines = [line.strip() for line in block[2].splitlines()
                 if not line.lstrip().startswith(('--', 'fail_if_success'))]
        yield block[1], lines


def costs(path):
    by_site = {}
    with path.open() as f:
        for row in csv.DictReader(f):
            key = row['tier'], int(row['statement'])
            if key in by_site or row['mode'] != 'complete' or row['result'] != 'closed':
                raise ValueError(f'Invalid measurement in {path} for {key}')
            by_site[key] = int(row['heartbeats'])
    return by_site


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ('old_tree', 'new_tree', 'old_cost', 'new_cost'):
        parser.add_argument(arg, type=Path)
    args = parser.parse_args()
    old, new = costs(args.old_cost), costs(args.new_cost)
    writer = csv.writer(sys.stdout, lineterminator='\n')
    writer.writerow(['tier', 'site', 'old_lines', 'new_lines', 'old_hb', 'new_hb',
                     'old_script', 'new_script'])
    names = sorted({f.name for root in [args.old_tree, args.new_tree]
                    for f in (root / ROOT).glob('*.lean')})
    for name in names:
        before = proofs(args.old_tree / ROOT / name)
        after = proofs(args.new_tree / ROOT / name)
        for site, ((a, b), (x, y)) in enumerate(zip(before, after, strict=True), 1):
            key = Path(name).stem, site
            if a != x:
                raise ValueError(f'Statement differs at {key}')
            writer.writerow([*key, len(b), len(y), old.pop(key), new.pop(key),
                             ' | '.join(b), ' | '.join(y)])
    if old or new or not names:
        raise ValueError('Measurements do not match the two corpora')


if __name__ == '__main__':
    main()
