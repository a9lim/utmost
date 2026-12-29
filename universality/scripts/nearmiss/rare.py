"""Which entries of a parent are read only on short queues, or only under
upstream's discipline for the parity queue (groups of k >= 1 pops and then a
push, a push being two half pushes)?

    python3 rare.py PARENT

For every entry: the least and the greatest queue length (raw cells at the
start of the command) of a command during which the entry is read, over 300
random instances; and the same over instances whose delivered commands keep
the discipline `1^k 0 0` (k >= 1) cyclically. An entry with a small maximum
is read only near the empty queue and could be the halt.
"""
import random
import sys

import layouts as LY
import tm
from nbhd import LAYOUT


def per_command_entries(M, L, c, word, limit=60):
    """[(cmd, len q, entries read)] for one instance."""
    t, head, state, left, R = L.tape(c, word)
    t += bytearray(64 + 8 * limit)
    out = []
    if L.start_turn:
        M.run(t, head, state, left, L.turnmask, 10 ** 5)
        st, head, state, *_ = M.run(t, head, state, left, L.turnmask, 10 ** 5)
    q, _ = L.decode(t, left, R, len(t) - 2)
    hw = head
    for k in range(limit):
        if q is None or len(q) > 200:
            break
        if len(t) < hw + 3 * len(q) + 64:
            t += bytearray(len(t))
        M.clear_used()
        arr = L.arrival(t, left, R)
        st, head, state, _, hk, h2 = M.run(t, head, state, left, L.turnmask, 6 * (hw + 10) + 200, arrive=arr)
        hw = max(hw, h2)
        cmd = None
        if st == 4:
            cmd = L.cmd_states.get(state)
            st, head, state, _, hk, h2 = M.run(t, head, state, left, L.turnmask, 6 * (hw + 10) + 200)
            hw = max(hw, h2)
        out.append((cmd, len(q), M.used_set()))
        if st != 0:
            break
        q, _ = L.decode(t, left, R, hw)
    return out


def main():
    name = sys.argv[1]
    L, P = LAYOUT[name]
    spec = P[name]
    tab, nst, nsym = tm.parse(spec)
    M = tm.Machine(tab, nst, nsym)
    rng = random.Random(5)
    stats = {'any': {}, 'disc': {}}
    for _ in range(3000):
        e = rng.randint(2, 4)
        c = [int(rng.random() < 0.6) for _ in range(2 ** e)]
        word = L.random_word(rng, rng.randint(1, 12))
        rows = per_command_entries(M, L, c, word)
        cmds = [r[0] for r in rows]
        # discipline: as delivered, every 0 is in a pair 0 0 preceded by a 1
        s = ''.join('x' if x is None else str(x) for x in cmds)
        disc = '000' not in s and '101' not in s and not s.startswith('01')
        for cmd, n, used in rows:
            for key in used:
                for kind in ('any',) + (('disc',) if disc else ()):
                    lo, hi = stats[kind].get(key, (10 ** 9, -1))
                    stats[kind][key] = (min(lo, n), max(hi, n))
    print(name, spec)
    for key in range(nst * nsym):
        q, a = divmod(key, nsym)
        e = tab[key]
        v = '---' if e is None else f'{e[0]}{"R" if e[1] > 0 else "L"}{chr(65 + e[2])}'
        print(f'  ({chr(65 + q)},{a}) {v}: any {stats["any"].get(key)}  discipline {stats["disc"].get(key)}')


if __name__ == '__main__':
    main()
