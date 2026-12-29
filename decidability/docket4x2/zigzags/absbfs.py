"""Abstract BFS for T23's fresh zone.
A state: (cells, h) where cells = tuple of window cells from E0-K (index 0) to the end (trailing zeros stripped,
but at least up to h+1), h = head index in the window if the head (A on a slot) is inside, else None (head left of window).
Left of the window: arbitrary. A cycle:
 - head inside: left sweep from h inside the window, cell by cell (tokens may straddle the boundary: nondeterministic outcome).
 - then (if the sweep left the window or the head was outside) the right sweep arrives at index 0 in a mode
   in {C, D, B, none}; else the right sweep starts inside at the turn.
 - the right sweep runs inside the window until it turns (head ends inside, or at index -1 = outside) or escapes.
BAD: a left turn whose turn cell (the cell made 1) has index >= K (i.e. >= E0)."""
import sys
from collections import deque
K = int(sys.argv[1]); MAXLEN = int(sys.argv[2])
def get(c, i): return c[i] if 0 <= i < len(c) else 0
def norm(c, h):
    c = list(c)
    while c and c[-1] == 0 and (h is None or len(c) - 1 > h): c.pop()
    return tuple(c), h
def right_sweep(c, x, mode):
    """sweep from index x in mode ('C' at x, 'D' at x, 'B' at x). returns list of outcomes (cells, h) or 'esc'."""
    c = list(c)
    q = mode
    steps = 0
    while True:
        steps += 1
        if steps > 10000: return 'loop'
        if x >= len(c) + 2 and q in 'CD' and not any(c[max(0,x-2):]): return 'esc'
        s = get(c, x)
        if x >= len(c): c += [0] * (x - len(c) + 1)
        if q == 'C':
            if s == 0: q = 'D'; x += 1
            else: c[x] = 0; return (c, x - 1)       # C1 -> 0LA: A at x-1
        elif q == 'D':
            if s == 0: q = 'C'; x += 1
            else: q = 'B'; x += 1                     # D1 -> 1RB
        elif q == 'B':
            if s == 1: c[x] = 0; q = 'C'; x += 1      # B1 -> 0RC
            else: c[x] = 1; x -= 1; q = 'C2'          # B0 -> 1LC
        elif q == 'C2':                               # C after B0, moving left: reads the 1 D wrote
            if s == 1: c[x] = 0; return (c, x - 1)    # t0
            else: return 'weird'
def left_sweep(c, h):
    """A on slot h (inside). returns list of ('turn', c, p) or ('exit', c) (nondeterministic) or ('halt',)."""
    out = []
    c = list(c); x = h
    while True:
        # A at x reading 0 (slot)
        l0, l1, l2 = x - 1, x - 2, x - 3
        if l0 < 0:
            # token starts at slot x=0 with all of L outside: slot becomes 0 (e or turn) or 1 (b or halt)
            for v in (0, 1):
                c2 = list(c); c2[x] = v; out.append(('exit', c2))
            return out
        if c[l0] == 1:   # eat
            c[x] = 0; c[l0] = 0; x = l0; continue
        # c[l0] == 0
        if l1 < 0:
            # L1 outside: turn (L0 := 1 at index l0, slot 0) or b (slot 1, L0 1, L1 0 outside) / halt
            c2 = list(c); c2[l0] = 1; out.append(('turn', c2, l0))
            c3 = list(c); c3[x] = 1; c3[l0] = 1; out.append(('exit', c3))
            return out
        if c[l1] == 0:   # turn
            c[l0] = 1; return out + [('turn', c, l0)]
        # c[l1] == 1
        if l2 < 0:
            c2 = list(c); c2[x] = 1; c2[l0] = 1; c2[l1] = 0; out.append(('exit', c2))
            return out
        if c[l2] == 1: return out + [('halt',)]
        c[x] = 1; c[l0] = 1; c[l1] = 0; x = l2
def succ(state):
    c, h = state
    res = []
    if h is not None:
        for o in left_sweep(c, h):
            if o[0] == 'halt': continue
            if o[0] == 'turn':
                _, c2, p = o
                if p >= K: res.append('BAD'); continue
                r = right_sweep(c2, p + 2, 'C')
                res.append(r)
            else:
                res.extend(arrivals(o[1]))
    else:
        res.extend(arrivals(c))
    return res
def arrivals(c):
    out = [(list(c), None)]   # the right sweep turns before the window
    for mode in ('C', 'D', 'B'):
        out.append(right_sweep(c, 0, mode))
    # B-arrival writing into cell -1? B at 0 reading 0 -> 1LC -> C at -1 (outside, the 1 D wrote) -> t0, A at -2: head outside
    return out
start = norm((0,) * K, None)   # window initially: K old cells arbitrary... use all combos
starts = []
import itertools
for bits in itertools.product([0, 1], repeat=K):
    starts.append(norm(bits, None))
    for h in range(K):
        if bits[h] == 0 and (h + 1 >= K or True):
            starts.append(norm(bits, h))
seen = set(); dq = deque()
for s in starts:
    if s not in seen: seen.add(s); dq.append(s)
bad = 0; other = set()
while dq:
    s = dq.popleft()
    for r in succ(s):
        if r == 'BAD':
            bad += 1
            if bad <= 5: print('BAD from', s)
            continue
        if r in ('esc', 'loop', 'weird'):
            other.add(r); continue
        c2, h2 = r
        if h2 is not None and h2 < 0: h2 = None
        n = norm(c2, h2)
        if len(n[0]) > MAXLEN: continue
        if n not in seen: seen.add(n); dq.append(n)
print('states', len(seen), 'bad', bad, other)
