"""The 20-instruction front of the notes, section 6.2, against the system it
is said to run. Not a candidate: the system has one product, so it is a
counter. The point checked is only that the table does what the notes say.

    command 0: closed cell: pop.   open cell: append 1 0, stay.
    command 1: closed cell: pop.   open cell: append 1 0, pop.
    halt: empty queue at a command 0.

    python3 front20.py
"""
import random

from bench import BL, cmds, parse, random_program, register, any_word

Q20 = '0RC1LA2LB_0RD2LB1LA_1RE1RC2RC_1RF1RD2RD_---1LF0LA_2LG0RD0LA_0LA1LG2LG'


def reference(c, word, limit):
    q, out = list(word), []
    for k in range(limit):
        b = c[k % len(c)]
        if not q:
            return out, ('halt' if b == 0 else 'empty at command 1')
        if q[0] == 0:
            q.pop(0)
        else:
            q += [1, 0]
            if b:
                q.pop(0)
        out.append(tuple(q))
    return out, 'running'


def check(runs, word, limit=120, cap=10 ** 6):
    c = cmds(runs)
    ref, end = reference(c, word, limit)
    reg = register(c)
    tape = [BL] * 4 + [BL] + [1 + b for b in reversed(reg)] + [BL] + [2 - b for b in word]
    left = 4
    head, state, tab = left + len(reg), 0, parse(Q20)
    k = -1
    used = set()
    for _ in range(cap):
        if head >= len(tape):
            tape.append(BL)
        key = (state, tape[head])
        used.add(key)
        if head == left and state in (0, 1):
            # a turn: the commands before this one are done
            if k >= 0:
                i = left + 1
                while tape[i] != BL:
                    i += 1
                q, i = [], i + 1
                while i < len(tape) and tape[i] != BL:
                    q.append(2 - tape[i])
                    i += 1
                if k < len(ref) and tuple(q) != ref[k]:
                    return f'command {k}: queue {tuple(q)} want {ref[k]}', used
            k += 1
            if k >= len(ref) and end == 'running':
                return 'agree-run', used
        if head < left:
            return ('left of the register' + (' (ref: empty at command 1)' if end == 'empty at command 1' and k >= len(ref) else ' EARLY')), used
        e = tab[key]
        if e is None:
            ok = end == 'halt' and k == len(ref) and key == (4, 0)
            return ('agree-halt' if ok else f'halt at command {k} entry {key}, ref {end} after {len(ref)}'), used
        tape[head], head, state = e[0], head + e[1], e[2]
    return 'cap', used


if __name__ == '__main__':
    rng = random.Random(1)
    tally, used = {}, set()
    for _ in range(600):
        runs = random_program(rng, rng.randint(2, 5), emax=4)
        word = any_word(rng, rng.randint(1, 7))
        s, u = check(runs, word)
        if s.startswith('command') or 'EARLY' in s or s.startswith('halt at'):
            print(runs, word, s)
        tally[s.split(':')[0] if s.startswith('command') else s] = tally.get(s.split(':')[0] if s.startswith('command') else s, 0) + 1
        used |= u
    print(tally)
    print('entries used:', len(used), 'of 21;', 'halt entry (E0,_) reached only at the halt' )
