"""A standard machine that runs Rule 110 with no background: the left side is
the CA's own growth into blank, the right side a register at a fixed CA
boundary. Bench: compare with Rule 110 on the same region, the cell to the
right of the boundary driven by the register's output column.

Layout (tape): _ [CA cells, leftmost always 1] [register r_0 .. r_{N-1}] _
Round: one rightward pass applies Rule 110 with the output written one cell
to the right (Cook's (4,3) trick: the state holds the two old cells to the
left), so the region keeps its left end on the tape while it grows left in
CA coordinates. At the register the pass reads r_0 as the old value of the
virtual cell b+1, writes the new x_b there (the register pops into the CA
region), integrates the rest of the register and appends its parity at the
blank (an LFSR queue: s_{k+N} = s_k ^ ... ^ s_{k+N-1}, period N+1). Then one
state walks back to the left blank.

Symbols: 0 = blank, 1 = CA 0, 2 = CA 1, 3 = register 0, 4 = register 1.
States:  A = old x_i is 0; B = old x_{i-1} x_i = 0 1; C = 1 1;
         D, E = integrator, parity 0, 1; F = return.
Usage: python r110std.py [trials] [rounds]
"""
import random, sys

def rule(a, b, c):
    return (110 >> (a * 4 + b * 2 + c)) & 1

# (state, symbol) -> (write, move, next)
T = {}
upd = {'A': lambda c: (c, 'A' if c == 0 else 'B'),
       'B': lambda c: (1, 'A' if c == 0 else 'C'),
       'C': lambda c: (1 - c, 'A' if c == 0 else 'C')}
for st, f in upd.items():
    for c in (0, 1):
        w, nx = f(c)
        T[(st, 1 + c)] = (1 + w, 'R', nx)               # CA cell
        T[(st, 3 + c)] = (1 + w, 'R', 'DE'[c])          # first register cell: pop
for p, st in enumerate('DE'):
    for v in (0, 1):
        T[(st, 3 + v)] = (3 + v, 'R', 'DE'[p ^ v])      # integrate
    T[(st, 0)] = (3 + p, 'L', 'F')                      # append parity, turn
for s in (1, 2, 3, 4):
    T[('F', s)] = (s, 'L', 'F')
T[('F', 0)] = (0, 'R', 'A')

def standard_string():
    states = 'ABCDEF'
    out = []
    for st in states:
        for sym in range(5):
            e = T.get((st, sym))
            out.append('---' if e is None else f"{e[0]}{e[1]}{'ABCDEF'[states.index(e[2])]}")
        out.append('_')
    return ''.join(out[:-1])

def run_tm(ca, reg, rounds):
    tape = {}
    for i, v in enumerate(ca):
        tape[i] = 1 + v
    for j, v in enumerate(reg):
        tape[len(ca) + j] = 3 + v
    pos, st = 0, 'A'
    snaps = []
    steps = 0
    while len(snaps) < rounds:
        sym = tape.get(pos, 0)
        w, d, nx = T[(st, sym)]
        tape[pos] = w
        pos += 1 if d == 'R' else -1
        if st == 'F' and nx == 'A':
            cells = [tape[k] for k in sorted(tape) if tape[k] in (1, 2)]
            regc = [tape[k] - 3 for k in sorted(tape) if tape[k] in (3, 4)]
            snaps.append((cells, regc))
        st = nx
        steps += 1
    return snaps, steps

def run_ref(ca, reg, rounds):
    x = list(ca)
    r = list(reg)
    out = []
    for t in range(rounds):
        s = r[0]
        ext = [0, 0] + x + [s]
        x = [rule(ext[i - 1], ext[i], ext[i + 1]) for i in range(1, len(ext) - 1)]
        while x and x[0] == 0:
            x.pop(0)
        r = r[1:] + [sum(r) % 2]
        out.append((x, r))
    return out

def main():
    trials = int(sys.argv[1]) if len(sys.argv) > 1 else 200
    rounds = int(sys.argv[2]) if len(sys.argv) > 2 else 60
    rng = random.Random(110)
    ok = 0
    for k in range(trials):
        n = rng.randint(1, 12)
        ca = [1] + [rng.randint(0, 1) for _ in range(n - 1)]
        reg = [rng.randint(0, 1) for _ in range(rng.randint(1, 9))]
        tm, _ = run_tm(ca, reg, rounds)
        ref = run_ref(ca, reg, rounds)
        good = True
        for t, ((c1, r1), (c2, r2)) in enumerate(zip(tm, ref)):
            # the TM stores the CA region from its leftmost 1 (cells left of it are blank)
            c1v = [v - 1 for v in c1]
            while c1v and c1v[0] == 0:
                c1v.pop(0)
            if c1v != c2 or r1 != r2:
                good = False
                print('mismatch trial', k, 'round', t, c1v, c2, r1, r2)
                break
        ok += good
    print(f'{ok}/{trials} agree for {rounds} rounds;',
          len(T), 'instructions,', 'table', standard_string())

if __name__ == '__main__':
    main()
