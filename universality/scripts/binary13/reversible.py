"""Which of the queue systems with a halt at (7, 3) and (3, 7) can forget.

Notes: ../../13x2.md, section 7. A run (one block of the cyclic program) is
applied to every valid queue up to a length, and two queues that the same run
sends to the same queue are a collision: the run forgot which of them it read.
Valid means what the system's own appends make (after one pass every queue is
of that form), and the gate systems start each run with the gate closed.

    python3 reversible.py      # a few seconds
"""
import itertools


def strings(alpha, n):
    for m in range(n + 1):
        for t in itertools.product(alpha, repeat=m):
            yield ''.join(t)


# ---- one run of each system: (queue, k) -> queue, or None on the halt ----
def norm(n, single):
    """N1, M1, N0, M0 (strict.py, Norm): k appends then a delete of n."""
    def run(q, k):
        if not q:
            return None
        b = q[0]
        if k == 0:
            return q[1:] if b == n else None
        app = ('1' if b == single else '01')
        q = n + q[1:] + app + (('1' if n == single else '01') * (k - 1))
        return q[1:] if q[0] == n else None
    return run


def strict(q, k):
    """Strict Grill Tag (SF, SG37; strict.py, Strict): k appends, a delete."""
    if not q:
        return None
    if q[0] == '0':
        return q[1:] if k == 0 else None
    return q[1:] + '10' * k + '0'


def grill(q, k):
    """Grill Tag (FOLD, G37): the same, a 0 at k >= 1 is skipped (no halt)."""
    if not q:
        return None
    if q[0] == '0':
        return q[1:]
    return q[1:] + '10' * k + '0'


def bitqueue(q, k):
    """The bit queue of the (14, 2) and (4, 5): k = 0 deletes either bit."""
    if not q:
        return None
    return q[1:] + ('01' * k if q[0] == '1' else '1' * k)


def pq(q, k):
    """The parity queue of the (13, 2): k + 1 pops, then a push."""
    if len(q) < k + 1:
        return None
    odd = q[:k + 1].count('0') % 2
    return q[k + 1:] + ('101' if odd else '0101')


def gate(table):
    """(3, 7) gate tables, strict-chase.md section 4. A run is the commands
    of one program block; the gate starts closed; a popped t opens it.
    Actions: 'H' halt, 'D' dequeue, ('s'|'t', stay?)."""
    def step(state, c):
        g, q = state
        act = table[(g, c)]
        if act == 'H':
            return None
        if act == 'D':
            if not q:
                return None
            return (q[0] == 't', q[1:])
        letter, stay = act
        return (g if stay else False, q + letter)

    def run(q, block):
        state = (False, q)
        for c in block:
            state = step(state, c)
            if state is None:
                return None
        return state
    return run


GATES = {
    # closed 0, closed 1, open 0, open 1
    'SG37': ('H', 'D', ('t', True), ('s', False)),
    'D37': (('t', True), 'D', ('s', False), 'H'),
    'V37a': ('H', 'D', ('t', False), ('s', True)),
    'V37b': ('H', 'D', ('s', False), ('t', True)),
    'Y37': (('t', True), 'D', 'H', ('s', False)),
}


def collisions(run, queues, params):
    seen, hits = {}, []
    for p in params:
        seen.clear()
        for q in queues:
            r = run(q, p)
            if r is None:
                continue
            if r in seen and seen[r] != q:
                hits.append((p, seen[r], q, r))
            seen.setdefault(r, q)
    return hits


def main():
    N = 11
    nzz1 = [q for q in strings('01', N) if '00' not in q and (q == '' or q[-1] == '1')]
    no11 = [q for q in strings('01', N) if '11' not in q and (q == '' or q[-1] == '0')]
    pqv = [q for q in nzz1 if q.count('0') % 2 == 1]
    ks = range(0, 4)
    rows = [
        ('N1', norm('1', '0'), nzz1, ks), ('M1', norm('1', '1'), nzz1, ks),
        ('N0', norm('0', '0'), nzz1, ks), ('M0', norm('0', '1'), nzz1, ks),
        ('strict Grill Tag', strict, no11, ks), ('Grill Tag', grill, no11, ks),
        ('bit queue', bitqueue, nzz1, ks), ('parity queue', pq, pqv, ks),
    ]
    # SG37 and Y37: any block of commands; any queue over {s, t} is made by
    # their appends. V37a and V37b: the program is blocks 1^j 0, each closing
    # the gate, and their appends make queues ending in t (V37a) or s (V37b).
    # D37: blocks 1 0^k, any queue.
    anyblock = [''.join(b) for m in range(1, 6) for b in itertools.product('01', repeat=m)]
    ones0 = ['1' * j + '0' for j in range(0, 7)]
    one0k = ['1' + '0' * k for k in range(0, 6)]
    st = list(strings('st', 9))
    spec = {'SG37': (st, anyblock), 'Y37': (st, anyblock), 'D37': (st, one0k),
            'V37a': ([q for q in st if q == '' or q[-1] == 't'], ones0),
            'V37b': ([q for q in st if q == '' or q[-1] == 's'], ones0)}
    for name, t in GATES.items():
        table = {(False, 0): t[0], (False, 1): t[1], (True, 0): t[2], (True, 1): t[3]}
        run = gate(table)
        qs, ps = spec[name]
        rows.append((name, lambda q, b, run=run: run(q, [int(c) for c in b]), qs, ps))
    for name, run, qs, ps in rows:
        hits = collisions(run, qs, ps)
        if hits:
            p, a, b, r = min(hits, key=lambda h: len(h[1]) + len(h[2]))
            print(f'{name:17s} forgets   e.g. run {p}: {a!r} and {b!r} -> {r!r}')
        else:
            print(f'{name:17s} injective on {len(qs)} queues x {len(list(ps))} runs')


if __name__ == '__main__':
    main()
