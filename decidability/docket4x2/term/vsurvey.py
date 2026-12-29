#!/usr/bin/env python3
"""vsurvey.py: vmeasure.py over every hE hole of ../../data/4x2-narrow-exempt.tsv (its `narrowest`
exemption), with evtc's closed set (../evtc.py, default seed) regenerated into OUTDIR. One line a
machine, tab-separated, to stdout."""
import os, subprocess, sys
HERE = os.path.dirname(os.path.abspath(__file__))
out = sys.argv[1]
os.makedirs(out, exist_ok=True)
rows = [l.rstrip('\n').split('\t') for l in open(os.path.join(HERE, '..', '..', 'data', '4x2-narrow-exempt.tsv'))
        if not l.startswith('#') and not l.startswith('rank')]
print('rank\tmachine\tgroup\ttier\texemption\tpairs\tchain\tstrip\tlevels\tleft\tfirst_level')
for r in rows:
    rank, m, group, tier, narrowest = r[0], r[1], r[2], r[15], r[5]
    if narrowest == '-' or tier in ('wall',):
        print('\t'.join([rank, m, group, tier, narrowest, '-', '-', '-', '-', '-', 'skipped']))
        continue
    cf = os.path.join(out, m + '.closed')
    if not os.path.exists(cf):
        with open(cf, 'w') as f:
            subprocess.run([sys.executable, os.path.join(HERE, '..', 'evtc.py'), m], stdout=f, timeout=120)
    try:
        p = subprocess.run([sys.executable, os.path.join(HERE, 'vmeasure.py'), m, cf] + narrowest.split()
                           + ['-n', '200', '--levels', '4'], capture_output=True, text=True, timeout=600)
        lines = p.stdout.strip().split('\n')
    except subprocess.TimeoutExpired:
        print('\t'.join([rank, m, group, tier, narrowest, '-', '-', '-', '-', '-', 'timeout']))
        continue
    head = lines[0] if lines else ''
    pairs = head.split(' visit pairs')[0].split(', ')[-1] if 'visit pairs' in head else '0'
    chain = head.split('longest chain ')[-1] if 'longest chain' in head else '-'
    strip = levels = left = first = '-'
    for l in lines[1:]:
        l = l.strip()
        if l.startswith('best:'):
            strip = l.split('strip ')[1].split(',')[0]
            levels = l.split(', ')[1].split(' ')[0]
            left = l.split(', ')[2].split(' of')[0] + '/' + l.split(' of ')[1].split(' ')[0]
        if l.startswith('first level:'):
            first = l[len('first level: '):]
        if l.startswith('no pairs'):
            first = 'no pairs'
    print('\t'.join([rank, m, group, tier, narrowest, pairs, chain, strip, levels, left, first]))
    sys.stdout.flush()
