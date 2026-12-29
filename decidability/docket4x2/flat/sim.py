import sys, random
def parse(m):
    tm = {}
    for q, p in enumerate(m.split('_')):
        for x in range(2):
            t = p[3*x:3*x+3]
            tm[q, x] = None if t[0] == '-' else (int(t[0]), 1 if t[1] == 'R' else -1, ord(t[2]) - 65)
    return tm
def show(tape, head, q, lo=None, hi=None):
    ks = [k for k, v in tape.items() if v] + [head]
    lo = min(ks) if lo is None else lo; hi = max(ks) if hi is None else hi
    s = ''
    for c in range(lo, hi + 1):
        v = tape.get(c, 0)
        s += ('%s[%d]' % ('ABCD'[q], v)) if c == head else str(v)
    return s
def run(tm, q, tape, head, steps, cb=None):
    tape = dict(tape)
    for t in range(steps):
        x = tape.get(head, 0)
        if cb: cb(t, q, tape, head)
        tr = tm[q, x]
        if tr is None: return ('halt', t + 1, tape, head, q)
        w, d, q = tr
        tape[head] = w; head += d
    return ('run', steps, tape, head, q)
