"""The per-machine table of ../targets/4x2-open.md, regenerated.

  python3 table.py

Reads the open rows of ../data/4x2_open_span10_search_partial.tsv and the
probe results in rankprobe.tsv, runs each example start for 10^6 steps with
./sim, and prints one markdown row per machine.  The group and the map are the
hand classification of the document, kept here as a table.
"""
import csv
import os
import re
import subprocess

HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(HERE, '..', 'data', '4x2_open_span10_search_partial.tsv')

C, I, R = 'counter', 'integer', 'rational'
GROUP = {
    1: (I, 'x2'), 2: (R, '3/2, free'), 3: (R, '3/2'), 4: (R, '3/2, free'), 5: (I, 'x3'),
    6: (I, 'x2'), 7: (R, '3/2'), 8: (R, '3/2'), 9: (C, ''), 10: (R, '3/2'),
    11: (I, 'x3'), 12: (I, 'x2'), 13: (R, '3/2'), 14: (R, '3/2'), 15: (R, '3/2'),
    16: (I, 'x4'), 17: (I, 'x2'), 18: (C, ''), 19: (C, ''), 20: (I, 'x2'),
    21: (I, 'x2'), 22: (C, ''), 23: (R, '3/2'), 24: (C, ''), 25: (C, ''),
    26: (R, '3/2'), 27: (R, '5/3, free'), 28: (R, '3/2'), 29: (C, ''), 30: (I, 'x2'),
    31: (I, 'x3'), 32: (I, 'x2'), 33: (C, ''), 34: (R, '4/3'), 35: (I, 'x2'),
    36: (R, '3/2'), 37: (R, '3/2'), 38: (C, ''), 39: (C, ''), 40: (C, ''),
    41: (C, ''), 42: (I, 'x2'), 43: (C, ''), 44: (C, ''), 45: (C, ''),
    46: (I, 'x2'), 47: (C, ''), 48: (C, ''), 49: (C, ''),
}


def main():
    sim = os.path.join(HERE, 'sim')
    if not os.path.exists(sim):
        subprocess.run(['cc', '-O2', '-o', sim, os.path.join(HERE, 'sim.c')], check=True)
    probe = {r['machine']: r for r in csv.DictReader(open(os.path.join(HERE, 'rankprobe.tsv')), delimiter='\t')}
    rows = [r for r in csv.DictReader(open(DATA), delimiter='\t') if r['status'] == 'open']
    print('| # | Machine | Example start | Run of the example | Group | Rank probe |')
    print('|---|---|---|---|---|---|')
    for i, r in enumerate(rows, 1):
        out = subprocess.run([sim, r['machine'], r['example_start'], '1000000', '0'],
                             capture_output=True, text=True).stdout.strip().split('\n')[-1].split()
        run = 'halts at %s' % out[1] if out[0] == 'halt' else 'running at 10^6'
        p = probe[r['machine']]
        if p['result'] == 'rank':
            m = re.search(r'(\d+) levels?', p['detail'])
            rank = 'found' + (', %s levels' % m.group(1) if m else '')
        elif p['result'] == 'no rank':
            m = re.search(r'(\d+) closed set', p['detail'])
            rank = 'none found, %s closed set%s tried' % (m.group(1), '' if m.group(1) == '1' else 's')
        else:
            rank = 'timeout at 150 s'
        g, mult = GROUP[i]
        print('| %d | `%s` | `%s` | %s | %s | %s |' % (i, r['machine'], r['example_start'], run,
                                                    g + (' ' + mult if mult else ''), rank))


if __name__ == '__main__':
    main()
