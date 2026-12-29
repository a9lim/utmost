"""Print a table's run on a tape, one line per visit to a chosen state set.

    python3 trace.py SPEC TAPE HEAD STATE [STEPS] [--every]

TAPE is a string of symbol characters (default alphabet `_01stST` for up to
seven symbols, digits otherwise); HEAD is the index in TAPE; STATE a letter.
With --every every step is printed; otherwise only steps where the head
turns from left-moving to right-moving or back (sweep ends).
"""
import sys

ALPHA7 = '_01stST'


def parse(spec):
    rows = spec.split('_')
    nsym = len(rows[0]) // 3
    tab = {}
    for q, row in enumerate(rows):
        for a in range(nsym):
            e = row[3 * a: 3 * a + 3]
            tab[q, a] = None if e == '---' else (int(e[0]), 1 if e[1] == 'R' else -1, ord(e[2]) - 65)
    return tab, len(rows), nsym


def show(tape, head, q, alpha):
    lo = min([i for i, x in enumerate(tape) if x] + [head])
    hi = max([i for i, x in enumerate(tape) if x] + [head])
    s = ''
    for i in range(lo - 1, hi + 2):
        c = alpha[tape.get(i, 0)]
        s += ('[' + chr(65 + q) + c + ']') if i == head else c
    return s


def run(spec, tape, head, q, steps=200, every=False, alpha=None):
    tab, nst, nsym = parse(spec)
    alpha = alpha or {3: '_12', 7: ALPHA7}.get(nsym, '0123456789'[:nsym])
    t = {i: alpha.index(c) for i, c in enumerate(tape)}
    lastd = None
    for n in range(steps):
        a = t.get(head, 0)
        e = tab[q, a]
        if every:
            print(n, show(t, head, q, alpha))
        if e is None:
            print('HALT', n, show(t, head, q, alpha))
            return
        w, d, nq = e
        if not every and d != lastd:
            print(n, show(t, head, q, alpha))
        lastd = d
        t[head] = w
        head += d
        q = nq
    print('end', show(t, head, q, alpha))


if __name__ == '__main__':
    a = sys.argv[1:]
    every = '--every' in a
    a = [x for x in a if x != '--every']
    run(a[0], a[1], int(a[2]), ord(a[3]) - 65, int(a[4]) if len(a) > 4 else 200, every)
