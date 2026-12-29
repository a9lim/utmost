"""Exploratory simulator for the guess lane: halting, escape (head beyond support in a state that
runs off over blanks for ever), with step counts."""
import random, sys

def parse(spec):
    T = {}
    for q, row in enumerate(spec.split('_')):
        for s in range(2):
            c = row[3*s:3*s+3]
            T[(q, s)] = None if c[0] == '-' else (int(c[0]), -1 if c[1] == 'L' else 1, ord(c[2]) - 65)
    return T

def escapes(T, m):
    """(q, d): from q on blank cells beyond the support moving in direction d, it never turns."""
    out = set()
    for q in range(m):
        for d in (-1, 1):
            seen = set(); p = q; ok = False
            while True:
                if p in seen: ok = True; break
                seen.add(p)
                a = T[(p, 0)]
                if a is None or a[1] != d: break
                p = a[2]
            if ok: out.add((q, d))
    return out

def run(T, esc, q, tape, pos, cap):
    """tape: dict. Returns (outcome, steps): 'H' halt, 'E' escape, None cap."""
    lo = min(list(tape) + [pos]); hi = max(list(tape) + [pos])
    for t in range(cap):
        if pos < lo and (q, -1) in esc: return 'E', t
        if pos > hi and (q, 1) in esc: return 'E', t
        s = tape.get(pos, 0)
        a = T[(q, s)]
        if a is None: return 'H', t + 1
        w, d, q2 = a
        if w: tape[pos] = w
        else: tape.pop(pos, None)
        if w:
            lo = min(lo, pos); hi = max(hi, pos)
        pos += d; q = q2
    return None, cap

def fmt(q, tape, pos):
    ks = list(tape) + [pos]
    lo, hi = min(ks), max(ks)
    return chr(65+q) + ':' + ''.join(('[%d]' if i == pos else '%d') % tape.get(i, 0) for i in range(lo, hi+1))
