#!/usr/bin/env python3
"""All choices of the two blank entries A_ and B_ of the IDQ table.

For each choice, run one P command on many queues and read off what it
appends after the pop (the token), if it depends on the parity alone.
Then report the token pairs found. Notes: ../../5x4-architectures.md.
"""
import itertools
import random
from idq import parse, build, view, BL

ROWS = ['{A}1LA2LB3LA', '{B}2LB1LA3LE', '0LA1RC2RD3RC', '0LA2RC1RD3RC', '---3RC3RC3LE']


def spec_of(a, b):
    return '_'.join([ROWS[0].format(A=a), ROWS[1].format(B=b)] + ROWS[2:])


def one_p(tab, q, cap=4000):
    prog = [0, 1, 1]
    tape, right = build(prog, q)
    head, state, steps, started = right, 2, 0, False
    while steps < cap:
        if head < 1:
            tape.insert(0, BL); head += 1; right += 1
        if head >= len(tape):
            tape.append(BL)
        if head == right and state in (2, 3):
            if started:
                try:
                    return view(tape, right, 2)
                except AssertionError:
                    return 'bad tape'
            started = True
        e = tab[(state, tape[head])]
        if e is None:
            return 'halt'
        tape[head], head, state = e[0], head + e[1], e[2]
        steps += 1
    return 'cap'


def tokens(spec, rng):
    tab = parse(spec)
    tok = {}
    queues = [[]] + [[rng.randint(0, 1) for _ in range(rng.randint(1, 9))] for _ in range(40)]
    for q in queues:
        got = one_p(tab, q)
        if not isinstance(got, list):
            return None
        p = sum(q) % 2
        if q:
            if got[:len(q) - 1] != q[1:]:
                return None
            t = got[len(q) - 1:]
        else:
            t = None
            if (p, 'empty') in tok and tok[(p, 'empty')] != got:
                return None
            tok[(p, 'empty')] = got
            continue
        if p in tok and tok[p] != t:
            return None
        tok[p] = t
    if 0 not in tok or 1 not in tok:
        return None
    if tok[(0, 'empty')] != tok[0][1:]:
        return ('empty-mismatch', tok[0], tok[1], tok[(0, 'empty')])
    return (tok[0], tok[1])


def main():
    rng = random.Random(1)
    ents = [f'{w}{d}{s}' for w in '0123' for d in 'LR' for s in 'ABCDE']
    found = {}
    for a, b in itertools.product(ents, ents):
        spec = spec_of(a, b)
        t = tokens(spec, rng)
        if t is None:
            continue
        key = tuple(tuple(x) if isinstance(x, list) else x for x in t)
        found.setdefault(key, []).append((a, b))
    for key, lst in sorted(found.items(), key=lambda kv: str(kv[0])):
        print(key, len(lst), lst[:4])


if __name__ == '__main__':
    main()
