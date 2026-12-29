"""Rule 110 on finite configurations (zeros on both sides) as a standard
machine: Cook's (4, 3) sweep with the background replaced by the blank.
Symbols 0 = blank (CA 0 outside), 1 = CA 0 inside, 2 = CA 1.
States A: old x_i = 0; B: old x_{i-1} x_i = 0 1; C: 1 1; D: return.
The rightward pass writes new x_i into the cell holding old x_{i+1}; at the
right blank it writes the last new cell and turns; D walks back.
Bench: the region, read after each round, against Rule 110 on Z with zeros.
"""
import random, sys
def rule(a,b,c): return (110 >> (a*4+b*2+c)) & 1
T = {}
f = {'A': lambda c: (c, 'A' if c == 0 else 'B'),
     'B': lambda c: (1, 'A' if c == 0 else 'C'),
     'C': lambda c: (1 - c, 'A' if c == 0 else 'C')}
for st, g in f.items():
    for c in (0, 1):
        w, nx = g(c)
        T[(st, 1 + c)] = (1 + w, 'R', nx)
    w, _ = g(0)
    T[(st, 0)] = (1 + w, 'L', 'D')       # the virtual 0 at b+1: write new x_b, turn
T[('D', 1)] = (1, 'L', 'D'); T[('D', 2)] = (2, 'L', 'D'); T[('D', 0)] = (0, 'R', 'A')
def table():
    S = 'ABCD'; out = []
    for st in S:
        out.append(''.join('---' if (st, s) not in T else f"{T[(st,s)][0]}{T[(st,s)][1]}{T[(st,s)][2]}" for s in range(3)))
    return '_'.join(out)
def run_tm(cells, rounds):
    tape = {i: 1 + v for i, v in enumerate(cells)}
    pos, st, snaps = 0, 'A', []
    while len(snaps) < rounds:
        w, d, nx = T[(st, tape.get(pos, 0))]
        tape[pos] = w; pos += 1 if d == 'R' else -1
        if st == 'D' and nx == 'A':
            v = [tape[k] - 1 for k in sorted(tape) if tape[k]]
            while v and v[0] == 0: v.pop(0)
            while v and v[-1] == 0: v.pop()
            snaps.append(v)
        st = nx
    return snaps
def run_ref(cells, rounds):
    x = list(cells); out = []
    for _ in range(rounds):
        e = [0, 0] + x + [0, 0]
        x = [rule(e[i-1], e[i], e[i+1]) for i in range(1, len(e)-1)]
        while x and x[0] == 0: x.pop(0)
        while x and x[-1] == 0: x.pop()
        out.append(x)
    return out
rng = random.Random(4); ok = 0; N = int(sys.argv[1]) if len(sys.argv) > 1 else 300
for k in range(N):
    n = rng.randint(1, 15)
    cells = [1] + [rng.randint(0, 1) for _ in range(n - 2)] + ([1] if n > 1 else [])
    ok += run_tm(cells, 80) == run_ref(cells, 80)
print(f'{ok}/{N} agree for 80 rounds;', len(T), 'instructions:', table())
