#!/usr/bin/env python3
"""Small TM simulator for the seas lane. Tape as dict; config printing."""
import sys, random

def parse(spec):
    T = {}
    for q, part in enumerate(spec.split('_')):
        for s in range(2):
            a = part[3*s:3*s+3]
            if a in ('---', '1Z0', '0Z0') or a[2] == 'Z':
                T[(q, s)] = None
            else:
                T[(q, s)] = (int(a[0]), 1 if a[1] == 'R' else -1, ord(a[2]) - 65)
    return T

def fmt(q, tape, pos, lo=None, hi=None):
    nz = [k for k, v in tape.items() if v]
    if lo is None:
        lo = min(nz + [pos])
    if hi is None:
        hi = max(nz + [pos])
    out = []
    for i in range(lo, hi + 1):
        c = str(tape.get(i, 0))
        out.append('[' + c + ']' if i == pos else c)
    return chr(65 + q) + ':' + ''.join(out)

def parse_cfg(s):
    q = ord(s[0]) - 65
    body = s[2:]
    tape = {}
    pos = None
    i = 0
    j = 0
    while j < len(body):
        ch = body[j]
        if ch == '[':
            pos = i
            j += 1
            continue
        if ch == ']':
            j += 1
            continue
        tape[i] = int(ch)
        i += 1
        j += 1
    return q, tape, pos

def run(T, q, tape, pos, steps, cb=None):
    """Run; cb(t,q,tape,pos) each step before acting. Returns (status, t, q, pos)."""
    for t in range(steps):
        if cb is not None:
            r = cb(t, q, tape, pos)
            if r:
                return ('cb', t, q, pos)
        s = tape.get(pos, 0)
        a = T[(q, s)]
        if a is None:
            return ('halt', t + 1, q, pos)
        w, d, nq = a
        tape[pos] = w
        pos += d
        q = nq
    return ('fuel', steps, q, pos)

if __name__ == '__main__':
    spec = sys.argv[1]
    q, tape, pos = parse_cfg(sys.argv[2])
    steps = int(sys.argv[3])
    T = parse(spec)
    every = int(sys.argv[4]) if len(sys.argv) > 4 else 1
    def cb(t, q, tape, pos):
        if t % every == 0:
            print('%6d %s' % (t, fmt(q, tape, pos)))
    print(run(T, q, tape, pos, steps, cb))
