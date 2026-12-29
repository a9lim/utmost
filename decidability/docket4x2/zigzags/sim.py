"""Small simulator for (4,2) machines, tapes as dicts."""
import random

def parse(spec):
    T = {}
    for q, row in enumerate(spec.split('_')):
        for s in range(2):
            c = row[3*s:3*s+3]
            T[q, s] = None if c[0] == '-' else (int(c[0]), -1 if c[1] == 'L' else 1, ord(c[2]) - 65)
    return T

def run(T, q, tape, pos, fuel, trace=None):
    """returns (outcome, q, tape, pos, steps); outcome 'halt' or 'fuel' or callback-stop"""
    for t in range(fuel):
        s = tape.get(pos, 0)
        a = T[q, s]
        if trace is not None:
            r = trace(t, q, tape, pos)
            if r: return ('stop', q, tape, pos, t)
        if a is None:
            return ('halt', q, tape, pos, t + 1)
        w, d, nq = a
        tape[pos] = w
        pos += d
        q = nq
    return ('fuel', q, tape, pos, fuel)

def show(q, tape, pos, lo=None, hi=None):
    ks = [k for k, v in tape.items() if v] + [pos]
    lo = min(ks) if lo is None else lo
    hi = max(ks) if hi is None else hi
    s = ''
    for i in range(lo, hi + 1):
        c = str(tape.get(i, 0))
        s += '[' + c + ']' if i == pos else c
    return 'ABCD'[q] + ':' + s
