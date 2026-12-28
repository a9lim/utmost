"""V37b of strict-chase.md section 4, at the command level and in group form.

Command level (the gate table): closed 0 halts; closed 1 dequeues and the
gate opens on a t; open 0 appends s and closes; open 1 appends t and stays.
The program is runs 1^j 0 (a run with j = 0 is a 0 at a closed gate, the
halt, so j >= 1), so every run starts and ends with the gate closed.

Group form: the queue is groups s^a t.  A run with j ones takes one group
s^a t and appends t^(q - a) s, q = j - 1; a > q is the halt.  So every t of
the queue takes one entry of the program, and every s takes one 1 from the
run of the next t.  `check` compares the two forms.
"""
import random

HALT = 'halt'


def cmd_run(js, letters, ptr, nruns):
    """Command level: nruns runs from pointer ptr. Returns (letters, ptr), HALT or 'empty'."""
    q, h, g = list(letters), 0, False
    for _ in range(nruns):
        j = js[ptr % len(js)]
        for c in [1] * j + [0]:
            if not g:
                if c == 0:
                    return HALT
                if h >= len(q):
                    return 'empty'
                g = q[h] == 't'
                h += 1
            elif c == 0:
                q.append('s')
                g = False
            else:
                q.append('t')
        ptr += 1
    return q[h:], ptr


def groups_of(letters):
    """The a of each group s^a t, and the number of trailing s."""
    out, a = [], 0
    for x in letters:
        if x == 's':
            a += 1
        else:
            out.append(a)
            a = 0
    return out, a


def letters_of(groups, tail=0):
    return [x for a in groups for x in ['s'] * a + ['t']] + ['s'] * tail


def group_run(qs, groups, tail, ptr, n):
    """n runs in group form on the stream groups (+ tail trailing s)."""
    out_stream = []
    gs = list(groups)
    i = 0
    for _ in range(n):
        if i >= len(gs):
            # the next groups come from what has been appended
            more, tail2 = groups_of(['s'] * tail + out_stream)
            gs, i, tail, out_stream = more, 0, tail2, []
            if not gs:
                # only s left: the run takes them one 1 each
                return HALT if tail > qs[ptr % len(qs)] else 'empty'
        a, q = gs[i], qs[ptr % len(qs)]
        if a > q:
            return HALT
        out_stream += ['t'] * (q - a) + ['s']
        i += 1
        ptr += 1
    rest = letters_of(gs[i:], tail) + out_stream
    return rest, ptr


def check(trials=3000, seed=37):
    rng = random.Random(seed)
    n = halts = 0
    for _ in range(trials):
        js = [rng.choice((1, 1, 2, 2, 3, 3, 4)) for _ in range(rng.randint(1, 7))]
        qs = [j - 1 for j in js]
        letters = [rng.choice('stt') for _ in range(rng.randint(1, 10))]
        ptr = rng.randrange(len(js))
        nr = rng.randint(1, 60)
        ref = cmd_run(js, letters, ptr, nr)
        g, tail = groups_of(letters)
        got = group_run(qs, g, tail, ptr, nr)
        if ref in (HALT, 'empty') or got in (HALT, 'empty'):
            assert ref == got, (js, letters, ptr, nr, ref, got)
            halts += ref == HALT
            continue
        assert ref == got, (js, letters, ptr, nr, ref, got)
        n += 1
    return n, halts


def staircase_check(trials=2000, groups=200, seed=1):
    """Section 5: the (S0 + i)-th s of the stream has X0 + Q(i) - A(i) t before it."""
    rng = random.Random(seed)
    ok = 0
    for _ in range(trials):
        qs = [rng.randint(0, 4) for _ in range(rng.randint(1, 6))]
        w = [rng.choice('st') for _ in range(rng.randint(1, 8))]
        ptr = rng.randrange(len(qs))
        st, h, A, p = list(w), 0, [], ptr
        while len(A) < groups:
            a = 0
            while h < len(st) and st[h] == 's':
                a += 1
                h += 1
            if h >= len(st):
                break
            h += 1
            q = qs[p % len(qs)]
            p += 1
            if a > q:
                break
            A.append(a)
            st += ['t'] * (q - a) + ['s']
        if len(A) < groups:
            continue
        X0, S0 = w.count('t'), w.count('s')
        B, tc = [], 0
        for c in st:
            if c == 't':
                tc += 1
            else:
                B.append(tc)
        H = Qc = 0
        for i, a in enumerate(A, 1):
            H += a
            Qc += qs[(ptr + i - 1) % len(qs)]
            assert B[S0 + i - 1] == X0 + Qc - H, (qs, w, ptr, i)
        ok += 1
    return ok


def regime(qs, groups, ptr, maxsteps=200000, cap=5000):
    """Run the group form with cycle detection: 'halt', 'empty', 'cycle', 'big' or 'long'."""
    from collections import deque
    P = len(qs)
    dq, pend, seen = deque(groups), 0, set()
    for step in range(maxsteps):
        if not dq:
            return 'empty'
        a, q = dq.popleft(), qs[ptr % P]
        ptr += 1
        if a > q:
            return HALT
        if q == a:
            pend += 1
        else:
            dq.append(pend + 1)
            pend = 0
            dq.extend([0] * (q - a - 1))
        if len(dq) > cap:
            return 'big'
        if step % 7 == 0:
            key = (tuple(dq), pend, ptr % P)
            if key in seen:
                return 'cycle'
            seen.add(key)
    return 'long'


def regimes(trials=1500, seed=5):
    """Section 5: outcomes by the mean of the program (below, at, above 2)."""
    from collections import Counter
    rng = random.Random(seed)
    out = {}
    for name, cond in (('mean < 2', lambda s, P: s < 2 * P),
                       ('mean = 2', lambda s, P: s == 2 * P),
                       ('mean > 2', lambda s, P: s > 2 * P)):
        c = Counter()
        for _ in range(trials):
            P = rng.randint(1, 7)
            while True:
                qs = [rng.randint(0, 4) for _ in range(P)]
                if cond(sum(qs), P):
                    break
            gs = [rng.choice((0, 1, 1, 2)) for _ in range(rng.randint(1, 30))]
            c[regime(qs, gs, rng.randrange(P))] += 1
        out[name] = dict(c)
    return out


if __name__ == '__main__':
    print('runs compared (agree, halts):', check())
    print('staircase invariance, streams checked:', staircase_check())
    for k, v in regimes().items():
        print(k, v)
