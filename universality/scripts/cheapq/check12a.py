"""T12a (12 states, 23 instructions and a halt) against its system, Sigma2.

    python3 check12a.py [instances] [seed]

Sigma2, on letters o = `1`, c = `1 0` (front cell always 1):
  pop:  remove the first letter; halt on the empty queue.
  push: if the number of c is even, the last letter (an o) becomes c and o is
        appended (q' o -> q' c o; the empty queue becomes o);
        if odd, c o is appended.
The queue is compared after every command.
"""
import random, sys
from tm12 import *
from probe1 import T12A, NAMES

def cells(q):
    out = []
    for x in q:
        out += [1] if x == 'o' else [1, 0]
    return out

def letters(cs):
    q, i = [], 0
    while i < len(cs):
        assert cs[i] == 1, ('front not 1', cs)
        if i + 1 < len(cs) and cs[i + 1] == 0:
            q.append('c'); i += 2
        else:
            q.append('o'); i += 1
    return q

def ref(cmd, q):
    if cmd:                       # pop
        return None if not q else q[1:]
    if not q:
        return ['o']
    if q.count('c') % 2 == 0:
        assert q[-1] == 'o'
        return q[:-1] + ['c', 'o']
    return q + ['c', 'o']

def run(tab, cmds, gap, q, limit, used):
    t = dict(enumerate(layout(cmds, gap, cells(q))))
    pos = 0
    for done in range(limit):
        cmd = cmds[done % len(cmds)]
        want = ref(cmd, q)
        try:
            pos, _ = cycle(tab, t, pos, used)
        except Halt:
            return ('halt', done, want is None)
        if want is None:
            return ('wrong-nohalt', done, q)
        reg, g, got = decode(t, pos)
        if got != cells(want):
            return ('wrong', done, (got, cells(want), q, cmd))
        q = want
    return ('running', limit, len(q))

def rand_q(rng, n):
    q = [rng.choice('oc') for _ in range(n)]
    if q:
        q[-1] = 'o'
    return q

def main(n=400, seed=12):
    rng = random.Random(seed)
    tab = parse_rows(T12A)
    used = set()
    out, cmdsum = {}, 0
    for _ in range(n):
        d = rng.randint(1, 5)
        cmds = [rng.randint(0, 1) for _ in range(1 << d)]
        r = run(tab, cmds, rng.randint(1, 4), rand_q(rng, rng.randint(0, 8)), 150, used)
        out[r[0]] = out.get(r[0], 0) + 1
        if r[0].startswith('wrong') or (r[0] == 'halt' and not r[2]):
            print('FAIL', cmds, r); break
        cmdsum += r[1]
    print(spec(T12A, NAMES))
    print(out, cmdsum, 'commands compared')
    print(len(used), 'entries read; unread:', sorted(set(tab) - used))

if __name__ == '__main__':
    main(*(int(a) for a in sys.argv[1:]))
