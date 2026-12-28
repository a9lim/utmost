#!/usr/bin/env python3
"""End to end: upstream's (13, 2) on its own tape, the abstract parity queue,
and PQ54 on the fused program, on the same random programs and queues.

Notes: ../../5x4-architectures.md, section 3.

Upstream (lean-upstream/.lake/packages/utms, UTMs/Binary13): a program is
code(groups) = D^k1 A D^k2 A ... (true = D), of length 2^d; the tape is
pairs(program d 0 cmds) ++ 0 :: queue 2 w with the head in L on its first
cell; w is Good (made of the words 1 and 0 1, odd number of zeros).

The compile to PQ54: rotate the commands by one (the first D pops w's first
bit), fuse every A with the D after it into P, write P = 0, D = 1, and put
the string on the tape plainly (r_j = s_(j+1)), doubled if its weight is
odd. The queue is w without its first bit, each bit complemented.
"""
import random
import sys

# ---- upstream's (13, 2) --------------------------------------------------
NAMES = 'A B D F I J L M P U V W X'.split()
U132 = '0RB1RA_0RI1RB_1RJ1RD_0RU0LD_1RM1RA_0RP0LL_0LM1LL_1LF1LL_---1LL_0RA1RV_0RU1RW_0RD1RX_1RW0RU'


def parse_named(spec, names):
    tab = {}
    for q, row in zip(names, spec.split('_')):
        for a in range(2):
            e = row[3 * a: 3 * a + 3]
            tab[(q, a)] = None if e == '---' else (int(e[0]), 1 if e[1] == 'R' else -1, e[2])
    return tab


def encode(d, w):
    if d == 0:
        return list(w)
    h = 2 ** (d - 1)
    u, v = w[:h], w[h:]
    return encode(d - 1, [a ^ b for a, b in zip(u, v)]) + encode(d - 1, v)


def pairs(xs):
    out = []
    for b in xs:
        out += [1, b]
    return out


def code(groups):
    out = []
    for k in groups:
        out += [1] * k + [0]
    return out


def upstream_tape(groups, w):
    cmds = code(groups)
    d = len(cmds).bit_length() - 1
    assert 2 ** d == len(cmds)
    return pairs(encode(d, cmds)) + [0] + [1, 1, 0] + list(w)


def run_named(tab, tape, start, cap):
    tape = dict(enumerate(tape))
    head, state, steps = 0, start, 0
    while steps < cap:
        e = tab[(state, tape.get(head, 0))]
        steps += 1
        if e is None:
            return steps
        tape[head], head, state = e[0], head + e[1], e[2]
    return None


# ---- the abstract parity queue -------------------------------------------
def token(b):
    return [1, 0, 1] if b else [0, 1, 0, 1]


def zeros(w):
    return w.count(0) % 2 == 1


def abstract(groups, w, cap):
    """Commands executed before the halt (the halting D counted), or None."""
    cmds = code(groups)
    q = list(w)
    for t in range(cap):
        c = cmds[t % len(cmds)]
        if c == 1:
            if not q:
                return t + 1
            q = q[1:]
        else:
            q = q + token(not zeros(q))
    return None


# ---- PQ54 ----------------------------------------------------------------
PQ54 = '1LD1LA2LB3LA_1LA2LB1LA3LE_0LA1RC2RD3RC_1RD2RC1RD3RC_---3RC3RC3LE'


def parse(spec):
    tab = {}
    for q, row in enumerate(spec.split('_')):
        for a in range(len(row) // 3):
            e = row[3 * a: 3 * a + 3]
            tab[(q, a)] = None if e == '---' else (int(e[0]), 1 if e[1] == 'R' else -1, ord(e[2]) - 65)
    return tab


def fuse(cmds):
    """rotate by one, then A D -> P. Returns the string (P = 0, D = 1)."""
    rot = cmds[1:] + cmds[:1]
    assert rot[-1] == 1 and rot[-2] == 0
    out, i = [], 0
    while i < len(rot):
        if rot[i] == 0:
            assert rot[i + 1] == 1
            out.append(0)
            i += 2
        else:
            out.append(1)
            i += 1
    return out


def pq54_tape(groups, w):
    s = fuse(code(groups))
    if sum(s) % 2:
        s = s + s
    N = len(s) - 1
    r = [s[j + 1] for j in range(N)]
    q = [1 - b for b in w[1:]]
    tape = [1 + b for b in reversed(q)] + [3] + [1 + r[j] for j in reversed(range(N))] + [3, 0]
    return tape, len(tape) - 1, s


def run_pq54(groups, w, cap):
    """(halting step count, commands executed) or None."""
    tape, head, s = pq54_tape(groups, w)
    tab = parse(PQ54)
    T = dict(enumerate(tape))
    right = head
    state, steps, turns = 2, 0, 0
    # count turns: the head on the blank right of the end x, in R
    while steps < cap:
        e = tab[(state, T.get(head, 0))]
        steps += 1
        if e is None:
            return steps, turns
        if state == 2 and T.get(head, 0) == 0 and head == right:
            turns += 1
        T[head], head, state = e[0], head + e[1], e[2]
    return None


def fused_commands(groups, n_abstract):
    """Fused commands that cover abstract commands 2 .. n (the first D is
    applied by the compile); the last of them is the halting D."""
    s = fuse(code(groups))
    t, k = 1, 0
    while t < n_abstract:
        t += 2 if s[k % len(s)] == 0 else 1
        k += 1
    assert t == n_abstract
    return k


def random_groups(rng, d):
    n = 2 ** d
    while True:
        g, tot = [], 0
        while tot < n:
            k = rng.randint(1, 5)
            g.append(k)
            tot += k + 1
        if tot == n:
            return g


def random_good(rng, words):
    while True:
        w = []
        for _ in range(words):
            w += [1] if rng.random() < 0.5 else [0, 1]
        if zeros(w):
            return w


def main():
    rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 13)
    trials = int(sys.argv[2]) if len(sys.argv) > 2 else 300
    tab13 = parse_named(U132, NAMES)
    tally = {}
    for _ in range(trials):
        d = rng.randint(2, 6)
        groups = random_groups(rng, d)
        w = random_good(rng, rng.randint(1, 8))
        a = abstract(groups, w, 400)
        u = run_named(tab13, upstream_tape(groups, w), 'L', 3 * 10 ** 6)
        p = run_pq54(groups, w, 3 * 10 ** 6)
        ok = (a is None) == (u is None) == (p is None)
        if ok and a is not None:
            # the fused machine halts on the D that is the abstract halt
            ok = p[1] == fused_commands(groups, a)
        key = ('halt' if a is not None else 'run') if ok else 'MISMATCH'
        tally[key] = tally.get(key, 0) + 1
        if not ok and tally[key] <= 3:
            print('MISMATCH', groups, w, a, u, p)
    print(tally)


if __name__ == '__main__':
    main()
