"""Two short probes for the (7, 3) lane. Neither is a search for a machine.

1. `after_empty`: what FOLD does once the word is empty (the claim of the
   notes, section 3.3: W runs left past the register's left blank, and with
   blank tape there the machine cycles).

2. `neighbours`: a check of the hand claim "no single change to FOLD frees an
   entry". For every entry h of FOLD (21) taken out, and every single other
   entry (20) replaced by each of its 41 other values, the table is run on a
   few systems in INV's layout and must agree with Grill Tag at every run up
   to the run that empties the word, without touching h. 17,220 tables,
   seconds. Tables that only differ from FOLD at h are the 21 base cases.

    python3 probe.py
"""
import random

from bench import (FOLD, Run, any_word, cmds, encode_inv, grill_words, names, parse, random_program, spaced_word)

ST = 'L0 L1 R0 R1 E0 E1 W'.split()


def entry_name(key):
    return f'({ST[key[0]]},{"_01"[key[1]]})'


def after_empty(runs, word, extra=4000):
    ref = grill_words(runs, word, 400)
    if ref[-1]:
        return None
    tape, head, state = encode_inv(runs, word)
    m = Run(FOLD, tape, head, state)
    left_blank = m.head - len(tape[1:tape.index(0, 1)]) - 0  # index of the register's left blank
    left_blank = 64                                           # lpad: tape[0] is that blank
    c = cmds(runs)
    k = j = 0
    # run to the rest that ends run len(ref) - 1 (the word is empty; the queue is the late 0)
    while j < len(ref) - 1:
        prev = m.state
        m.step()
        if m.state == 0 and prev not in (0, 1):
            if c[k % len(c)] == 1:
                j += 1
            k += 1
    seen = {}
    trail = []
    passed_left = None
    for t in range(extra):
        key = (m.state, m.head, tuple(m.tape))
        if key in seen:
            period = t - seen[key]
            return dict(period=period, cycle=[entry_name(e) for e in trail[seen[key]:]],
                        passed_left=passed_left, head_rel=m.head - left_blank)
        seen[key] = t
        trail.append((m.state, m.tape[m.head] if 0 <= m.head < len(m.tape) else 0))
        if m.head < left_blank and passed_left is None:
            passed_left = (t, ST[m.state])
        m.step()
    return dict(period=None, passed_left=passed_left, head_rel=m.head - left_blank,
                growth=len([x for x in m.tape if x]))


def table_string(tab):
    rows = []
    for q in range(7):
        row = ''
        for a in range(3):
            e = tab[(q, a)]
            row += '---' if e is None else f'{e[0]}{"R" if e[1] == 1 else "L"}{chr(65 + e[2])}'
        rows.append(row)
    return '_'.join(rows)


def agrees_until_empty(tab, h, system, cap):
    """True if the table agrees with Grill Tag up to the run that empties the
    word (or to the limit) and never reads entry h before that."""
    runs, word, ref, c, tape, head = system
    tape = [0] * 8 + list(tape)
    head += 8
    state = 0
    k = j = 0
    last = len(ref) - 1
    for _ in range(cap):
        if head >= len(tape):
            tape.append(0)
        if head < 0:
            return False
        key = (state, tape[head])
        if key == h:
            return False
        e = tab[key]
        prev = state
        tape[head], head, state = e[0], head + e[1], e[2]
        if state == 0 and prev > 1:
            cmd = c[k % len(c)]
            k += 1
            if cmd == 1:
                j += 1
                sep = head + 1
                if sep >= len(tape) or tape[sep] != 0:
                    return False
                q, i = [], sep + 1
                while i < len(tape) and tape[i] != 0:
                    q.append(2 - tape[i])
                    i += 1
                if tuple(q) != ref[j] + (0,):
                    return False
                if j == last:
                    return True
    return False


def fold_steps(system):
    runs, word, ref, c, tape, head = system
    m = Run(FOLD, tape, head, 0)
    k = j = 0
    while j < len(ref) - 1:
        prev = m.state
        m.step()
        if m.state == 0 and prev not in (0, 1):
            if c[k % len(c)] == 1:
                j += 1
            k += 1
    return m.steps


def neighbours(nsys=14, seed=11):
    rng = random.Random(seed)
    systems = []
    while len(systems) < nsys:
        runs = random_program(rng, rng.randint(2, 5), emax=4)
        word = spaced_word(rng, rng.randint(2, 7)) if rng.random() < 0.5 else any_word(rng, rng.randint(2, 7))
        ref = grill_words(runs, word, 30)
        if len(ref) < 6:
            continue
        tape, head, _ = encode_inv(runs, word)
        systems.append((runs, word, ref, cmds(runs), tape, head))
    caps = [3 * fold_steps(s) + 200 for s in systems]
    base = parse(FOLD)
    keys = sorted(base)
    options = [(w, d, s) for w in range(3) for d in (-1, 1) for s in range(7)]
    tried = 0
    survivors = []
    base_cases = []
    for h in keys:
        tab = dict(base)
        if all(agrees_until_empty(tab, h, s, cap) for s, cap in zip(systems, caps)):
            base_cases.append(entry_name(h))
        for e in keys:
            if e == h:
                continue
            for opt in options:
                if opt == base[e]:
                    continue
                tab = dict(base)
                tab[e] = opt
                tried += 1
                if all(agrees_until_empty(tab, h, s, cap) for s, cap in zip(systems, caps)):
                    t2 = dict(tab)
                    t2[h] = None
                    survivors.append((entry_name(h), entry_name(e), opt, table_string(t2)))
    return tried, base_cases, survivors


if __name__ == '__main__':
    rng = random.Random(3)
    shown = 0
    stats = {}
    for _ in range(400):
        runs = random_program(rng, rng.randint(2, 5), emax=4)
        word = spaced_word(rng, rng.randint(1, 6))
        r = after_empty(runs, word)
        if r is None:
            continue
        key = (r['period'], tuple(r.get('cycle', ())), r['passed_left'][1] if r['passed_left'] else None)
        stats[key] = stats.get(key, 0) + 1
        if shown < 3:
            print('runs', runs, 'word', word, '->', r)
            shown += 1
    print('after the word empties, FOLD (period, cycle, state that first passes the left blank): count')
    for key, n in sorted(stats.items(), key=lambda kv: -kv[1]):
        print('  ', key, n)

    tried, base_cases, survivors = neighbours()
    print(f'neighbours: {tried} tables tried; entries of FOLD unused before the word empties: {base_cases}')
    print(f'survivors: {len(survivors)}')
    for s in survivors:
        print('  ', s)
