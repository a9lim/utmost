#!/usr/bin/env python3
"""hsx.py LIST PROCS: for each machine, the frontier patterns whose configurations all halt within
MAXS steps without reading a free cell (as the halters lane's haltsoon.py), then a rank over the
machine's evtc closed set with those exempt (left ones, right ones, both), --sweep, 20 s."""
import os, re, subprocess, sys
from itertools import product
from concurrent.futures import ThreadPoolExecutor
U = os.environ['UTMOST']; MAXW = 6; MAXS = 100

def parse(spec):
    T = {}
    for q, row in enumerate(spec.split('_')):
        for s in range(2):
            c = row[3 * s:3 * s + 3]
            T[(q, s)] = None if c[0] == '-' else (int(c[0]), -1 if c[1] == 'L' else 1, ord(c[2]) - 65)
    return T

def halts_known(T, q, known, side):
    tape = dict(known); pos = 0
    for t in range(MAXS):
        if pos not in tape:
            if (side == 'L' and pos < 0) or (side == 'R' and pos > 0): tape[pos] = 0
            else: return None
        a = T[(q, tape[pos])]
        if a is None: return t + 1
        tape[pos] = a[0]; pos += a[1]; q = a[2]
    return None

def soon(spec):
    T = parse(spec); out = {'L': [], 'R': []}
    for side in 'LR':
        for q in range(4):
            for s in (0, 1):
                for L in range(MAXW + 1):
                    for w in product((0, 1), repeat=L):
                        known = {0: s}
                        for i, x in enumerate(w): known[(i + 1) if side == 'L' else -(i + 1)] = x
                        if halts_known(T, q, known, side) is None: continue
                        sh = False
                        for L2 in range(L):
                            k2 = {0: s}
                            for i, x in enumerate(w[:L2]): k2[(i + 1) if side == 'L' else -(i + 1)] = x
                            if halts_known(T, q, k2, side) is not None: sh = True; break
                        if sh: continue
                        ws = ''.join(map(str, w))
                        out[side].append(('%s:[%d]%s.*' % ('ABCD'[q], s, ws)) if side == 'L' else ('%s:.*%s[%d]' % ('ABCD'[q], ws[::-1], s)))
    return out

def rank(m, pats):
    closed = [l.strip() for l in open('evtc/%s.txt' % m) if l.strip()]
    args = ['nice', '-n', '12', U, 'rank', m, '--sweep', '--time-limit', '20', '--threads', '1']
    for p in closed: args += ['--closed', p]
    for p in pats: args += ['--exempt', p]
    try:
        t = subprocess.run(args, capture_output=True, text=True, timeout=200)
        t = t.stdout + t.stderr
    except subprocess.TimeoutExpired:
        return 'timeout'
    if 'rank found and checked' in t: return 'RANK'
    mm = re.search(r'(\d+) class transitions are left', t)
    return mm.group(1) if mm else '?'

def one(m):
    hs = soon(m)
    res = []
    for k, pats in (('L', hs['L']), ('R', hs['R']), ('LR', hs['L'] + hs['R'])):
        res.append('%s=%s(%d)' % (k, rank(m, pats) if pats else '-', len(pats)))
    return m + '\t' + ' '.join(res) + '\t' + ' '.join(hs['L'] + hs['R'])

ms = [l.split()[0] for l in open(sys.argv[1]) if l.strip()]
with ThreadPoolExecutor(int(sys.argv[2])) as ex:
    for r in ex.map(one, ms): print(r, flush=True)
