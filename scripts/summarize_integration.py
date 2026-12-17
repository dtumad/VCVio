#!/usr/bin/env python3
"""Check replay against the saved observations and print the comparison by corpus."""

import csv
from collections import defaultdict
from pathlib import Path
import sys

MODES = ('split', 'replay', 'combined', 'combinedReplay', 'core', 'bridge', 'exact',
         'simp', 'evalSimp', 'arithmetic', 'normalized')


def summarize(path):
    sites = defaultdict(dict)
    with path.open() as stream:
        for row in csv.DictReader(stream):
            key = row['file'], row['site'], row['goal']
            if row['mode'] in sites[key]:
                raise ValueError(f'{path}: duplicate {key}')
            sites[key][row['mode']] = row
    if not sites or any(set(s) != set(MODES) for s in sites.values()):
        raise ValueError(f'{path}: incomplete measurements')
    print(path.name, len(sites), 'goals')
    for mode in MODES:
        data = [s[mode] for s in sites.values()]
        print(mode, 'closed', sum(d['goals'] == '0' for d in data),
              'accepted', sum(d['goals'] != 'error' for d in data))
    for left, right in [('split', 'replay'), ('combined', 'combinedReplay')]:
        for key, pair in sites.items():
            for col in ('goals', 'goal_hash'):
                if pair[left][col] != pair[right][col]:
                    raise ValueError(f'{path}: {key} differs on {col}')
        lhs, rhs = (sum(int(s[m]['raw_heartbeats'] or 0) for s in sites.values())
                    for m in (left, right))
        print(f'{left}: {lhs/1000:.3f} vs {rhs/1000:.3f} ({lhs/rhs - 1:+.2%})')
    return sites


if __name__ == '__main__':
    for arg in sys.argv[1:]:
        summarize(Path(arg))
