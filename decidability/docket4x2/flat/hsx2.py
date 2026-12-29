#!/usr/bin/env python3
"""hsx2.py LIST PROCS [EVTCDIR]: as hsx.py, but a frontier pattern qualifies when every configuration in it
halts OR enters the evtc closed set (a pattern '.*u[x]v' or 'u[x]v.*' matched on known cells) within MAXS
steps without reading a free cell. Then a rank with those exempt: left, right, both; --sweep, 20 s."""
import os, re, subprocess, sys
from itertools import product
from concurrent.futures import ThreadPoolExecutor
U = os.environ['UTMOST']; MAXW = int(os.environ.get('MAXW', 6)); MAXS = int(os.environ.get('MAXS', 200))
EV = sys.argv[3] if len(sys.argv) > 3 else 'evtc'

def parse(spec):
    T = {}
    for q, row in enumerate(spec.split('_')):
        for s in range(2):
            c = row[3 * s:3 * s + 3]
            T[(q, s)] = None if c[0] == '-' else (int(c[0]), -1 if c[1] == 'L' else 1, ord(c[2]) - 65)
    return T

def npats(m):
    out = []
    for l in open('%s/%s.txt' % (EV, m)):
        l = l.strip()
        if not l: continue
        q = ord(l[0]) - 65; body = l[2:]
        mm = re.fullmatch(r'(\.\*)?([01]*)\[([01])\]([01]*)(\.\*)?', body)
        out.append((q, bool(mm.group(1)), mm.group(2), int(mm.group(3)), mm.group(4), bool(mm.group(5))))
    return out

def inN(NP, q, tape, pos, side, known_lo, known_hi):
    # side 'R': cells >= known_lo known (right of the frontier blank); side 'L': cells <= known_hi known
    for (pq, lfree, u, x, v, rfree) in NP:
        if pq != q or tape.get(pos, 0) != x: continue
        ok = True
        # left part
        for i, ch in enumerate(reversed(u)):
            c = pos - 1 - i
            if side == 'R' and c < known_lo: ok = False; break
            if tape.get(c, 0) != int(ch): ok = False; break
        if not ok: continue
        if not lfree:  # left half exactly u: cells left of pos - len(u) blank, must be known
            if side == 'R': continue
            if any(tape.get(c, 0) for c in tape if c < pos - len(u)): continue
        for i, ch in enumerate(v):
            c = pos + 1 + i
            if side == 'L' and c > known_hi: ok = False; break
            if tape.get(c, 0) != int(ch): ok = False; break
        if not ok: continue
        if not rfree:
            if side == 'L': continue
            if any(tape.get(c, 0) for c in tape if c > pos + len(v)): continue
        return True
    return False

def settles(T, NP, q, known, side):
    tape = dict(known); pos = 0
    klo = min(known); khi = max(known)
    for t in range(MAXS):
        if pos not in tape:
            if (side == 'L' and pos < 0) or (side == 'R' and pos > 0): tape[pos] = 0
            else: return None
        if t > 0 and inN(NP, q, tape, pos, side, klo, khi): return t
        a = T[(q, tape[pos])]
        if a is None: return t + 1
        tape[pos] = a[0]; pos += a[1]; q = a[2]
    return None

def soon(spec):
    T = parse(spec); NP = npats(spec); out = {'L': [], 'R': []}
    for side in 'LR':
        for q in range(4):
            for s in (0, 1):
                found = []
                for L in range(MAXW + 1):
                    for w in product((0, 1), repeat=L):
                        if any(tuple(w[:len(f)]) == f for f in found): continue
                        known = {0: s}
                        for i, x in enumerate(w): known[(i + 1) if side == 'L' else -(i + 1)] = x
                        if side == 'R':
                            if inN(NP, q, known, 0, 'R', min(known), max(known)): continue
                        else:
                            if inN(NP, q, known, 0, 'L', min(known), max(known)): continue
                        if settles(T, NP, q, known, side) is None: continue
                        found.append(tuple(w))
                        ws = ''.join(map(str, w))
                        out[side].append(('%s:[%d]%s.*' % ('ABCD'[q], s, ws)) if side == 'L' else ('%s:.*%s[%d]' % ('ABCD'[q], ws[::-1], s)))
    return out

def rank(m, pats):
    closed = [l.strip() for l in open('%s/%s.txt' % (EV, m)) if l.strip()]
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

if __name__ == '__main__':
    ms = [l.split()[0] for l in open(sys.argv[1]) if l.strip()]
    with ThreadPoolExecutor(int(sys.argv[2])) as ex:
        for r in ex.map(one, ms): print(r, flush=True)
