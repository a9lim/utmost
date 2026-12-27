"""A wider check of the same hand claim as probe.py, with an observer that
does not depend on how a table comes to rest.

Observer: a command is counted each time the head reads the register's left
blank in L0 or L1 (the turn; the state is the command). At the turn after a
command 1 the queue (the cells after the first blank right of the register)
must be Grill Tag's word after that run, with or without the late 0, the
same way at every run of every system. A table passes if it agrees up to the
run that empties the word (or 30 runs) on every test system and never reads
the entry h. This is a probe of "FOLD's layout is one entry short", not a
search for a machine: the tape code, the register and the observer are fixed.

    python3 probe2.py single     # h any of 21, one other entry changed: 17,220 tables
    python3 probe2.py double     # h and two others among the 11 free entries: about 830,000
"""
import random
import sys
from itertools import combinations

from bench import FOLD, cmds, encode_inv, grill_words, parse, random_program, spaced_word, any_word
from probe import entry_name, table_string

PAD = 12


def make_systems(nsys, seed):
    rng = random.Random(seed)
    systems = []
    while len(systems) < nsys:
        runs = random_program(rng, rng.randint(2, 5), emax=4)
        word = spaced_word(rng, rng.randint(2, 7)) if rng.random() < 0.5 else any_word(rng, rng.randint(2, 7))
        ref = grill_words(runs, word, 30)
        if len(ref) < 6:
            continue
        tape, head, _ = encode_inv(runs, word)
        systems.append((cmds(runs), ref, [0] * PAD + list(tape), head + PAD))
    return systems


def run(tab, h, system, cap, late):
    """late: None (not yet known), 0 or 1 cells of late 0. Returns (ok, late)."""
    c, ref, tape0, head = system
    tape = list(tape0)
    state = 0
    k = 0
    j = 0
    last = len(ref) - 1
    prev_cmd = 0
    n = len(tape)
    for _ in range(cap):
        if head >= n:
            tape.append(0)
            n += 1
        elif head < PAD:
            return False, late          # left of the register's left blank before the word empties
        a = tape[head]
        key = (state, a)
        if key == h:
            return False, late
        if head == PAD:
            if state > 1 or a != 0:
                return False, late
            if state != c[k % len(c)]:
                return False, late
            if prev_cmd == 1:
                j += 1
                i = PAD + 1
                while i < n and tape[i] != 0:
                    i += 1
                q = []
                i += 1
                while i < n and tape[i] != 0:
                    q.append(2 - tape[i])
                    i += 1
                q = tuple(q)
                if late is None:
                    if q == ref[j] + (0,):
                        late = 1
                    elif q == ref[j]:
                        late = 0
                    else:
                        return False, late
                elif q != (ref[j] + (0,) if late else ref[j]):
                    return False, late
                if j == last:
                    return True, late
            prev_cmd = state
            k += 1
        e = tab[key]
        tape[head], head, state = e[0], head + e[1], e[2]
    return False, late


def passes(tab, h, systems, caps):
    late = None
    for s, cap in zip(systems, caps):
        ok, late = run(tab, h, s, cap, late)
        if not ok:
            return False
    return True


def fold_caps(systems):
    base = parse(FOLD)
    caps = []
    for s in systems:
        lo, hi = 1, 1 << 22
        # smallest cap at which FOLD itself passes, by doubling
        cap = 64
        while not run(base, None, s, cap, None)[0]:
            cap *= 2
            assert cap < hi
        caps.append(4 * cap)
    return caps


def main(mode):
    systems = make_systems(14, 11)
    caps = fold_caps(systems)
    base = parse(FOLD)
    assert passes(base, None, systems, caps)
    keys = sorted(base)
    free = [(2, 0), (3, 0)] + [(q, a) for q in (4, 5, 6) for a in range(3)]
    options = [(w, d, s) for w in range(3) for d in (-1, 1) for s in range(7)]
    tried = 0
    survivors = []
    if mode == 'single':
        for h in keys:
            for e in keys:
                if e == h:
                    continue
                for opt in options:
                    if opt == base[e]:
                        continue
                    tab = dict(base)
                    tab[e] = opt
                    tried += 1
                    if passes(tab, h, systems, caps):
                        survivors.append((h, tab))
    else:
        for h in free:
            others = [e for e in free if e != h]
            for e1, e2 in combinations(others, 2):
                for o1 in options:
                    if o1 == base[e1]:
                        continue
                    tab = dict(base)
                    tab[e1] = o1
                    # cheap filter: with e1 changed and e2 as in FOLD the first system often fails
                    for o2 in options:
                        if o2 == base[e2]:
                            continue
                        tab[e2] = o2
                        tried += 1
                        if passes(tab, h, systems, caps):
                            survivors.append((h, dict(tab)))
    print(f'{mode}: {tried} tables, {len(survivors)} pass the first {len(systems)} systems')
    if survivors:
        more = make_systems(200, 5)
        mcaps = fold_caps(more)
        for h, tab in survivors:
            ok = passes(tab, h, more, mcaps)
            t2 = dict(tab)
            t2[h] = None
            print('  ', entry_name(h), table_string(t2), 'passes 200 more' if ok else 'fails on more systems')


if __name__ == '__main__':
    main(sys.argv[1] if len(sys.argv) > 1 else 'single')
