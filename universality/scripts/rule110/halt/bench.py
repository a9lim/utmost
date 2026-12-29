"""Bench of the halting machines against Rule 110.
R110F  (4,3): 1LD1RA2RB_2LD2RA2RC_2LD2RA1RC_0RA1LD2LD (no halt).
R110H6 (6,3): R110F with (B,_) -> 2LE; E: 2 -> 2LF; F: 1 -> 1LD, 2 -> halt.
         Halts in the round whose old configuration ends 1 0 1.
R110H4 (4,4): R110F with the wall cell written 3 after a round that ended in
         B: (B,_) -> 3LD, (B,3) -> 2RC, (C,3) -> 1RA, (A,_) -> halt.
         Halts in the round after the configuration ended 1 0 1.
Each machine runs from a random word (ending in 1, length >= 3) on a blank
tape; after every round the tape is checked against Rule 110, and the round
of halting against the first configuration ending in 101.
Usage: python3 bench.py [N] [rounds]
"""
import random, sys
def rule(a, b, c): return (110 >> (a * 4 + b * 2 + c)) & 1
def ca(x):
    e = [0, 0] + x + [0]
    return [rule(e[i], e[i + 1], e[i + 2]) for i in range(len(x) + 1)]   # window grows left by one
def parse(s):
    T = {}
    for q, row in zip('ABCDEF', s.split('_')):
        for a in range(len(row) // 3):
            w = row[3 * a:3 * a + 3]
            T[(q, a)] = None if w == '---' else (int(w[0]), w[1], w[2])
    return T
R110F = parse('1LD1RA2RB---_2LD2RA2RC---_2LD2RA1RC---_0RA1LD2LD---')
R110H6 = parse('---1RA2RB_2LE2RA2RC_2LD2RA1RC_0RA1LD2LD_------2LF_---1LD---')
R110H4 = parse('---1RA2RB---_3LD2RA2RC2RC_2LD2RA1RC1RA_0RA1LD2LD---')
def run(T, x, rounds, cap=10**7):
    tape = {i: 1 + v for i, v in enumerate(x)}; pos, q = 0, 'A'; snaps = []; steps = 0
    while len(snaps) < rounds and steps < cap:
        a = tape.get(pos, 0); act = T.get((q, a))
        if act is None: return snaps, True
        w, d, q2 = act; tape[pos] = w; pos += 1 if d == 'R' else -1; steps += 1
        if q == 'D' and q2 == 'A':
            v = [min(tape[k], 2) - 1 for k in sorted(tape) if tape[k]]
            snaps.append(v)
        q = q2
    return snaps, False
rng = random.Random(11); N = int(sys.argv[1]) if len(sys.argv) > 1 else 300
R = int(sys.argv[2]) if len(sys.argv) > 2 else 60
ok = {'F': 0, 'H6': 0, 'H4': 0}
for k in range(N):
    n = rng.randint(3, 20)
    x = [1] + [rng.randint(0, 1) for _ in range(n - 2)] + [1]
    if k % 3 == 0: x[-3:] = [0, 1, 1]          # bias toward late halts
    ref = [x]
    for _ in range(R + 1): ref.append(ca(ref[-1]))
    first = next((t for t, y in enumerate(ref) if y[-3:] == [1, 0, 1]), None)
    s, h = run(R110F, x, R); ok['F'] += (not h) and s == ref[1:R + 1]
    s, h = run(R110H6, x, R)   # halts during round first (0-based), after `first` full rounds
    exp = R if first is None or first >= R else first
    ok['H6'] += s == ref[1:exp + 1] and h == (first is not None and first < R)
    s, h = run(R110H4, x, R)   # halts one round later
    exp4 = R if first is None or first + 1 >= R else first + 1
    ok['H4'] += s == ref[1:exp4 + 1] and h == (first is not None and first + 1 < R)
print(f"{N} words, {R} rounds: R110F exact {ok['F']}/{N}; R110H6 exact and halts at the 101 round {ok['H6']}/{N}; R110H4 one round later {ok['H4']}/{N}")
