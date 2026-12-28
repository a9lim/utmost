#!/usr/bin/env python3
"""IPQ44: the 15-instruction (4, 4) table obtained from M64 by dropping the
push crossers, against its abstract system ("integrating parity queue").

Notes: ../../5x4-architectures.md, section 5.

Tape at a turn (left to right): _ q[n-1] .. q[0] x^j r[N-1] .. r[0] _ with the
head on the right blank in C. Bits b are symbols 1 + b, x is 3.

Abstract system, lists front first (q[0], r[0] nearest the middle):
  T(l)      prefix XOR from the front: T(l)_i = l_0 ^ .. ^ l_i
  command   parity(r) = T(r)[-1];   r := T(r)
  push (0)  q := T(q) ++ tok(parity q),  tok(0) = [0, 1], tok(1) = [1]
  delete(1) q := q[1:], halt if q is empty
"""
import random
import sys

IPQ44 = '1LB1LA2LB3LA_2RC2LB1LA3LD_0LA1RC2RC3RC_---3RC3RC3LD'


def parse(spec):
    tab = {}
    for q, row in enumerate(spec.split('_')):
        for a in range(4):
            e = row[3 * a: 3 * a + 3]
            tab[(q, a)] = None if e == '---' else (int(e[0]), 1 if e[1] == 'R' else -1, ord(e[2]) - 65)
    return tab


def T(l):
    out, p = [], 0
    for b in l:
        p ^= b
        out.append(p)
    return out


def abstract_step(r, q):
    c = T(r)[-1] if r else 0
    r = T(r)
    if c == 1:
        if not q:
            return None
        return r, q[1:]
    p = T(q)[-1] if q else 0
    return r, T(q) + ([0, 1] if p == 0 else [1])


def machine_turns(tab, r, q, j, turns):
    """Yield (r, q) at each turn, or 'halt'."""
    left = [1 + b for b in r] + [3] * j + [1 + b for b in q]    # nearest first
    tape = {i: s for i, s in enumerate(reversed(left))}
    head = len(left)
    state = 2
    for _ in range(turns):
        steps = 0
        while True:
            e = tab[(state, tape.get(head, 0))]
            if e is None:
                yield 'halt'
                return
            tape[head], head, state = e[0], head + e[1], e[2]
            steps += 1
            if state == 2 and tape.get(head, 0) == 0 and steps > 1:
                break
        # read back: register = bits right to left until the first x
        cells = []
        i = head - 1
        while tape.get(i, 0) != 0:
            cells.append(tape[i])
            i -= 1
        k = 0
        rr = []
        while k < len(cells) and cells[k] != 3:
            rr.append(cells[k] - 1)
            k += 1
        while k < len(cells) and cells[k] == 3:
            k += 1
        qq = [c - 1 for c in cells[k:]]
        yield (rr, qq)


def main():
    rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 44)
    tab = parse(IPQ44)
    tally = {'agree': 0, 'halt': 0, 'MISMATCH': 0}
    for _ in range(1000):
        N = rng.randint(1, 12)
        r = [rng.randint(0, 1) for _ in range(N)]
        q = [rng.randint(0, 1) for _ in range(rng.randint(0, 10))]
        s = (r, q)
        ok = True
        halted = False
        for got in machine_turns(tab, r, q, 1, 60):
            s = abstract_step(*s)
            if got == 'halt' or s is None:
                if not (got == 'halt' and s is None):
                    ok = False
                halted = True
                break
            if got != s:
                ok = False
                break
        tally['MISMATCH' if not ok else ('halt' if halted else 'agree')] += 1
    print(tally)


if __name__ == '__main__':
    main()
