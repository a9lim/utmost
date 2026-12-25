"""Checks behind universality/paradigms/README.md. Runs in a few seconds.

1. The transcription of U3,7 in wn.py tracks the cyclic tag reference.
2. Plain data cells placed in the program region of U3,7 and U2,13.
"""
import random
from wn import U37, U213, run, show, cts, enc37


def tracks37(apps, word, nsteps):
    """Compare the data word each time u1 arrives at the data front."""
    left = enc37(apps, nsteps + 2)
    ref = cts(apps, word, nsteps)
    tape = {i - len(left): s for i, s in enumerate(left)}
    tape.update({i: str(s) for i, s in enumerate(word)})
    pos, st, steps, prev, seen = 0, 'u1', 0, 'R', []
    while steps < 2_000_000 and len(seen) <= nsteps:
        sym = tape.get(pos, 'B')
        if st == 'u1' and prev == 'R' and sym in ('0', '1', 'B'):
            w, p = [], pos
            while tape.get(p, 'B') in ('0', '1'):
                w.append(int(tape[p])); p += 1
            seen.append(w)
        e = U37.get((st, sym))
        if e is None:
            break
        tape[pos], prev = e[0], e[1]
        pos += 1 if e[1] == 'R' else -1
        st = e[2]; steps += 1
    return seen[1:len(ref) + 1] == ref[:len(seen) - 1]


def brief(res):
    cells = show(res[4]).split()
    if len(cells) > 24:
        cells = cells[:6] + ['...(%d cells)...' % (len(cells) - 18)] + cells[-12:]
    return '%s in %s on %s after %d steps: %s' % (res[0], res[1], res[2], res[5], ' '.join(cells))


if __name__ == '__main__':
    random.seed(1)
    ok = True
    for _ in range(40):
        apps = [[random.randint(0, 1) for _ in range(random.randint(0, 4))]
                for _ in range(random.randint(1, 4))]
        word = [random.randint(0, 1) for _ in range(random.randint(1, 6))]
        ok &= tracks37(apps, word, 12)
    print('U3,7 tracks the cyclic tag system on 40 random systems:', ok)

    # l = lambda, o = slashed zero, s = slashed one
    for tok in ('0', '1'):
        res = run(U37, ['z', 'o', tok, tok], ['1', '0', '0'], max_steps=5000)
        print('U3,7  left z o %s %s, data 1 0 0 ->' % (tok, tok), brief(res))
    res = run(U213, ['l', 'o', '0', '1'], ['1', '0', '0'], max_steps=5000)
    print('U2,13 left l o 0 1, data 1 0 0 ->', brief(res))
