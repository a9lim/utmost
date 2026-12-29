"""Twelve states, 24 instructions, upstream's parity queue on a layout with
no double zero inside: the push exit sets the register's last value to 1,
and the queue sits behind a separator `0 1` (marker and a fixed one).

    python3 sep12.py [instances] [seed]

Layout: blank, pairs `1 b` (last value 1), delimiter 0, gap 1^g (g >= 1),
marker 0, fixed 1, queue in (1|01)*, blank. The head starts in M two cells
left of the first pair. Checked against the parity-queue reference after
every command (tape decoded at every turn); pushes may come in a row.
The pop of the empty queue is a no-op here (no halt entry is left).
"""
import random, sys

NAMES = 'UVWXZLMABIDK'
ROWS = {
    'U': ('0LZ', '1RV'),   # parity 0 on a marker; U0: push exit, step back
    'V': ('0RU', '1RW'),   # parity 0 on a value
    'W': ('0RD', '1RX'),   # parity 1 on a marker; W0: pop exit
    'X': ('1RW', '0RU'),   # parity 1 on a value
    'Z': ('1RB', '0RK'),   # Z0: last value := 1, into the walk; Z1: fixed 1 -> marker
    'L': ('0LM', '1LL'),
    'M': ('0RV', '1LL'),   # M0: the turn (V reads the blank as a value 0)
    'A': ('0RB', '1RA'),
    'B': ('0RI', '1RB'),
    'I': ('1LD', '1RA'),   # I0: end of a push
    'D': ('1RZ', '1RD'),   # D0: marker -> 1
    'K': ('1LL', '1LL'),   # the cell after the old fixed one becomes the fixed one
}
SPEC = '_'.join(''.join(ROWS[s]) for s in NAMES)


def parse(rows):
    tab = {}
    for s, (e0, e1) in rows.items():
        for b, e in ((0, e0), (1, e1)):
            tab[(s, b)] = None if e == '---' else (int(e[0]), 1 if e[1] == 'R' else -1, e[2])
    return tab


def enc(bits):
    if len(bits) == 1:
        return list(bits)
    h = len(bits) // 2
    u, v = bits[:h], bits[h:]
    return enc([a ^ b for a, b in zip(u, v)]) + enc(v)


def reference(cmd, q):
    """cmd 1 = pop (None on the empty queue), 0 = push."""
    if cmd:
        return None if not q else q[1:]
    return q + ([1, 0, 1] if q.count(0) % 2 == 0 else [0, 1, 0, 1])


def layout(cmds, gap, q):
    cells = []
    for b in enc([1 - c for c in cmds]) + [1]:
        cells += [1, b]
    return cells + [0] + [1] * gap + [0, 1] + list(q)


def decode(t):
    i = 0
    reg = []
    while t.get(i, 0) == 1:
        reg.append(t.get(i + 1, 0))
        i += 2
    assert reg[-1] == 1, 'last value not 1'
    j = i + 1
    g = 0
    while t.get(j, 0) == 1:
        g += 1
        j += 1
    assert t.get(j, 0) == 0 and t.get(j + 1, 0) == 1, 'no separator'
    j += 2
    hi = max(k for k, v in t.items() if v)
    return reg, g, [t.get(k, 0) for k in range(j, hi + 1)]


def run(tab, cmds, gap, q, limit, used, maxsteps=10 ** 6):
    t = dict(enumerate(layout(cmds, gap, q)))
    pos, st = -2, 'M'
    done, steps = 0, 0
    empty_pops = 0
    while done < limit:
        cmd = cmds[done % len(cmds)]
        want = reference(cmd, q)
        while True:
            key = (st, t.get(pos, 0))
            used.add(key)
            e = tab[key]
            if e is None:
                return ('halt', done, want is None)
            t[pos] = e[0]
            pos += e[1]
            st = e[2]
            steps += 1
            if steps > maxsteps:
                return ('steps', done, None)
            if st == 'M' and pos == -2:
                break
        if want is None:            # the reference halts; here a no-op
            want = q
            empty_pops += 1
        reg, g, got = decode(t)
        if got != want:
            return ('wrong', done, (got, want))
        q = want
        done += 1
    return ('running', done, empty_pops)


def random_cmds(rng, d, kmax=5):
    n = 1 << d
    while True:
        cmds = []
        while len(cmds) < n:
            cmds += [1] * rng.randint(1, kmax) + [0]
        if len(cmds) == n:
            return cmds


def main(n=400, seed=12):
    rng = random.Random(seed)
    tab = parse(ROWS)
    used = set()
    out, commands, emp = {}, 0, 0
    for _ in range(n):
        d = rng.randint(2, 5)
        if rng.random() < 0.5:
            cmds = random_cmds(rng, d)
        else:                       # any program, pushes in a row allowed
            cmds = [rng.randint(0, 1) for _ in range(1 << d)]
        q = []
        for _ in range(rng.randint(0, 7)):
            q += [1] if rng.random() < 0.5 else [0, 1]
        r = run(tab, cmds, rng.randint(1, 4), q, 150, used)
        out[r[0]] = out.get(r[0], 0) + 1
        if r[0] == 'wrong':
            print('WRONG', cmds, q, r)
            break
        commands += r[1]
        emp += r[2] or 0
    print(SPEC)
    print(out, commands, 'commands compared,', emp, 'empty pops (no-ops)')
    print(len(used), 'entries read; unread:', sorted(set(tab) - used))


if __name__ == '__main__':
    main(*(int(a) for a in sys.argv[1:]))
