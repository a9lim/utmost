"""Tiny TM simulator for exploring (4,2) machines. Tape as dict; config display Q:left[head]right."""
import sys
def parse(spec):
    T = {}
    for q, row in enumerate(spec.split('_')):
        for s in range(2):
            c = row[3*s:3*s+3]
            T[q, s] = None if c[0] == '-' or c[2] == 'Z' else (int(c[0]), -1 if c[1] == 'L' else 1, ord(c[2]) - 65)
    return T

class Run:
    def __init__(self, spec, q, cells, pos):
        self.T = parse(spec); self.q = q; self.tape = dict(enumerate(cells)); self.pos = pos
        self.steps = 0; self.halted = False
    def step(self):
        s = self.tape.get(self.pos, 0)
        a = self.T[self.q, s]
        if a is None:
            self.halted = True; return False
        w, d, q2 = a
        self.tape[self.pos] = w; self.pos += d; self.q = q2; self.steps += 1
        return True
    def show(self, lo=None, hi=None):
        ks = [k for k, v in self.tape.items() if v] + [self.pos]
        if lo is None: lo = min(ks)
        if hi is None: hi = max(ks)
        s = ''
        for i in range(lo, hi+1):
            c = '01'[self.tape.get(i, 0)]
            s += '[' + c + ']' if i == self.pos else c
        return 'ABCD'[self.q] + ':' + s
