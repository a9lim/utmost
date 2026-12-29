"""Job table of haskallcurry's (13, 2), by run: for every entry, the places
where it is read (region of the tape at the start of the command, and the
command), over random runs of upstream's parity queue.

    python3 jobs13.py [runs]

Regions: 'left' (blank left of the register), 'reg' (register pairs),
'delim', 'gap', 'marker', 'queue', 'end' (blank right of the queue).
Uses the bench of ../lab1222/pq.py (layout of the (13, 2), reference).
"""
import random, sys, os
sys.path.insert(0, os.path.join(os.path.dirname(__file__), '..', 'lab1222'))
import pq

NAMES = 'ABDFIJLMPUVWX'
T13 = '0RB1RA_0RI1RB_1RJ1RD_0RU0LD_1RM1RA_0RP0LL_0LM1LL_1LF1LL_---1LL_0RA1RV_0RU1RW_0RD1RX_1RW0RU'


def regions(m):
    """Region map at a turn: positions of register, delimiter, gap, marker."""
    on = sorted(k for k, v in m.t.items() if v)
    lo = on[0]
    i = lo
    while m.t.get(i, 0) == 1:      # pairs 1 b
        i += 2
    d = i
    j = d + 1
    while m.t.get(j, 0) == 1:
        j += 1
    mk = j
    hi = on[-1]
    def where(p):
        if p < lo: return 'left'
        if p < d: return 'reg'
        if p == d: return 'delim'
        if p < mk: return 'gap'
        if p == mk: return 'marker'
        if p <= hi: return 'queue'
        return 'end'
    return where


def main(runs=300, seed=13):
    rng = random.Random(seed)
    tab = pq.parse(T13, NAMES)
    seen = {}
    for _ in range(runs):
        d = rng.randint(2, 4)
        cmds = pq.random_cmds(rng, d)
        q = pq.random_queue(rng, rng.randint(0, 6))
        gap = rng.randint(2, 4)
        m = pq.TM(tab, pq.layout(cmds, gap, q))
        done = 0
        where = regions(m)
        while done < 60:
            cmd = cmds[done % len(cmds)]
            want = pq.reference(cmd, q)
            ctx = ('pop' if cmd else 'push') + ('/empty' if not q else '')
            while True:
                key = (m.st, m.t.get(m.pos, 0))
                seen.setdefault(key, {})
                tag = (ctx, where(m.pos))
                seen[key][tag] = seen[key].get(tag, 0) + 1
                r, _ = m.step()
                if r != 'ok':
                    break
                if m.at_turn():
                    break
            if r != 'ok' or want is None:
                break
            q = want
            done += 1
            where = regions(m)
    for s in NAMES:
        for b in (0, 1):
            k = (s, b)
            tags = seen.get(k, {})
            e = tab[k]
            act = '---' if e is None else f"{e[0]}{'R' if e[1] > 0 else 'L'}{e[2]}"
            items = sorted(tags.items(), key=lambda x: -x[1])
            print(f'{s}{b} {act}: ' + ', '.join(f'{c}@{w} {n}' for (c, w), n in items))


if __name__ == '__main__':
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 300)
