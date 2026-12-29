#!/usr/bin/env python3
"""famtc.py: closed-set patterns for a family of translated cyclers whose period grows with a
block count (decidability/targets/4x2-aside2.md, section 1).

    famtc.py SPEC SEEDFMT REP J0 J1 LBLOCK RBLOCK...

SEEDFMT is a configuration with `{}` where REP repeats j times, e.g. '111{}C[0]' with REP 01101:
for `---0LB_1LC0LC_1LA0RD_1RD1RC` the cyclers `111 (01101)^j C[0]` (tape order) move right one
cell every 7 + 18j steps and read nothing left of the first cell of `111`. For each j in J0..J1
the script runs one period (until the head first passes the seed's right end) and writes one
pattern per configuration of it, `src/pattern.rs` syntax: the cells below the lowest cell read
become `.*`; in the part left of the head, after a leading anchor (`0111` or `111`), the maximal
run of LBLOCK becomes `(LBLOCK)*`; in the part right of the head, before a trailing anchor
(`0111`), the maximal run of the first RBLOCK that occurs there becomes `(RBLOCK)*`. With J1 large
enough that every phase occurs with each run both empty and non-empty, the union is closed;
`utmost rank SPEC --closed P ...` checks it (for the machine above, J 0..6, blocks 01101 /
01111 01101: 122 patterns, 19 x 12 side states, with evtc.py's `D:.*[0]`).
"""
import sys


def parse(spec):
    T = {}
    for q, row in enumerate(spec.split('_')):
        for s in range(len(row) // 3):
            c = row[3 * s:3 * s + 3]
            T[(q, s)] = None if c[0] == '-' else (int(c[0]), -1 if c[1] == 'L' else 1, ord(c[2]) - 65)
    return T


def word(s):
    """'0110A[1]01' -> (state, tape dict, head cell)."""
    tape = {}
    i = k = 0
    q = pos = None
    while k < len(s):
        if s[k].isalpha():
            q, pos = ord(s[k]) - 65, i
            tape[i] = int(s[k + 2])
            i += 1
            k += 4
        else:
            tape[i] = int(s[k])
            i += 1
            k += 1
    return q, tape, pos


LANCH = ['0111', '111']
RANCH = ['0111']

def genL(s, b):
    for a in LANCH:
        if s.startswith(a):
            i = len(a); k = 0
            while s.startswith(b, i):
                i += len(b); k += 1
            return a + ('(%s)*' % b if k else '') + s[i:], k
    return s, 0

def genR(s, bs):
    for a in RANCH:
        if s.endswith(a):
            body = s[:-len(a)]
            for b in bs:
                k = 0; e = len(body)
                while e >= len(b) and body[e - len(b):e] == b:
                    e -= len(b); k += 1
                if k:
                    return body[:e] + '(%s)*' % b + a, k
            return s, 0
    return s, 0

def main():
    spec, fmt_, rep, j0, j1, lb = sys.argv[1:7]
    rbs = sys.argv[7:]
    T = parse(spec)
    pats = {}
    for j in range(int(j0), int(j1) + 1):
        q, tape, pos = word(fmt_.format(rep * j))
        hist = []
        hi = max(tape); lo = pos
        while True:
            hist.append((q, dict(tape), pos))
            a = T[(q, tape.get(pos, 0))]
            if a is None:
                print('# j=%d halts' % j, file=sys.stderr); return
            w, d, q = a
            tape[pos] = w; pos += d
            lo = min(lo, pos)
            if pos > hi:
                break
        for (q, tp, p) in hist:
            top = max([k for k, v in tp.items() if v] + [p])
            L = ''.join(str(tp.get(i, 0)) for i in range(lo, p))
            R = ''.join(str(tp.get(i, 0)) for i in range(p + 1, top + 1))
            gl, kl = genL(L, lb); gr, kr = genR(R, rbs)
            pat = '%s:.*%s[%d]%s' % ('ABCD'[q], gl, tp.get(p, 0), gr)
            pats.setdefault(pat, []).append((j, kl, kr))
    for x, v in pats.items():
        print(x)
main()
