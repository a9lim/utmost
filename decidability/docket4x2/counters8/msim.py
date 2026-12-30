"""T10 0LA1LB_0RC1RB_1LA0RD_0RB--- in macro steps.

A at j walks left to the nearest 1 p <= j and puts B on p-1.  B at i parses tokens:
  1    skip               (B at i+1)
  010  clear the middle   (B at i+3)
  00   set the second cell, A at i  (end of the macro step)
  011  halt
`step(t, i)` runs one parse from B at i and the walk after it; returns
('halt',) / ('walk',) (A walks off to the left for ever) / ('B', i2, info).
"""
import sys

def parse(t, i):
    """t: dict pos->1 (set of ones).  Parse from B at i.  Returns (kind, j, toks)."""
    toks = []
    while True:
        a = 1 if i in t else 0
        if a == 1:
            toks.append(('1', i)); i += 1; continue
        b = 1 if (i + 1) in t else 0
        if b == 0:
            t.add(i + 1); toks.append(('00', i)); return ('set', i, toks)
        c = 1 if (i + 2) in t else 0
        if c == 1:
            toks.append(('011', i)); return ('halt', i, toks)
        t.discard(i + 1); toks.append(('010', i)); i += 3

def walk(t, j):
    """A at j: nearest 1 at p <= j; returns p or None."""
    below = [p for p in t if p <= j]
    return max(below) if below else None

def show(t, lo=None, hi=None, marks=None):
    if not t: return '(blank)'
    lo = min(t) if lo is None else lo
    hi = max(t) if hi is None else hi
    s = ''
    for k in range(lo, hi + 1):
        ch = '1' if k in t else '0'
        if marks and k in marks: s += marks[k] + ch
        else: s += ch
    return s

def run(ones, i, steps=10000, verbose=True, stop=None):
    """Start with B at i."""
    t = set(ones)
    top = max(t) if t else i
    for n in range(steps):
        before_top = max(t) if t else -10**9
        lo = min(t) if t else i
        kind, j, toks = parse(t, i)
        if kind == 'halt':
            if verbose: print('HALT', n); return 'halt', n
        newtop = max(t)
        cross = newtop > before_top
        p = walk(t, j)
        if verbose:
            print('%4d B@%-3d %s%s' % (n, i, show(t, lo, newtop + 1, {i: '|'}), ' CROSS' if cross else ''))
        if stop and stop(t, j, toks, cross): return 'stop', n
        if p is None:
            if verbose: print('WALK', n); return 'walk', n
        i = p - 1
    return 'fuel', steps

if __name__ == '__main__':
    w = sys.argv[1]
    ones = {k for k, ch in enumerate(w) if ch == '1'}
    i = int(sys.argv[2]) if len(sys.argv) > 2 else 0
    run(ones, i, steps=int(sys.argv[3]) if len(sys.argv) > 3 else 200)
