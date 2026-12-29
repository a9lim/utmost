"""T12a with I0 and one more entry free: which tables still run a sound
letter queue (pop = remove the first sigma letter, halt exactly on the empty
pop, push = rewrite the last letter by a rule of the c-parity), and what
tokens do they push?  (cheap-queue.md section 3)

    python3 edit2.py
"""
import random, itertools, sys
from tm12 import parse_rows, layout, decode, Halt
from probe1 import T12A, NAMES
from check12a import cells, letters

ENTRIES = [w + d + s for w in '01' for d in 'LR' for s in NAMES] + ['---']

def cycle(tab, t, pos, maxsteps):
    st = 'U'; steps = 0
    while True:
        key = (st, t.get(pos, 0))
        e = tab[key]
        if e is None:
            raise Halt
        t[pos] = e[0]; pos += e[1]; prev = st; st = e[2]; steps += 1
        if prev == 'F' and key[1] == 0 and st == 'U':
            return pos
        if steps > maxsteps:
            raise RuntimeError

def step(tab, cmd, q, gap, maxsteps=600):
    """One command on letter queue q; returns new letter queue or 'HALT'."""
    t = dict(enumerate(layout([cmd] * 4, gap, cells(q))))
    try:
        pos = cycle(tab, t, 0, maxsteps)
    except Halt:
        return 'HALT'
    except RuntimeError:
        return None
    reg, g, cs = decode(t, pos)
    want_reg = [0, 0, 0, 0, 0 if cmd else 1, 1]   # register after one sweep
    if reg != want_reg:
        return None
    if not cs or cs[0] != 1:
        return [] if not any(cs) else None
    try:
        return letters(cs)
    except AssertionError:
        return None

def push_rule(tab):
    """Infer push: q -> q[:-1] + X[parity of #c]. Return (X0, X1) or None."""
    rule = {}
    for q in (['o'], ['o', 'o'], ['c', 'o'], ['o', 'c', 'o'], ['c', 'c', 'o'], ['o', 'o', 'c', 'o']):
        r = step(tab, 0, q, 2)
        if r is None or r == 'HALT' or r[:len(q) - 1] != q[:-1]:
            return None
        x = tuple(r[len(q) - 1:])
        p = q.count('c') & 1
        if rule.setdefault(p, x) != x:
            return None
    return rule.get(0), rule.get(1)

def ok_pop(tab):
    for q in (['o'], ['c', 'o'], ['o', 'o'], ['c', 'c', 'o'], ['o', 'c', 'o']):
        r = step(tab, 1, q, 2)
        if r != q[1:]:
            return False
    return step(tab, 1, [], 2) == 'HALT'

def verify(tab, rule, n=60, seed=3):
    rng = random.Random(seed)
    for _ in range(n):
        q = [rng.choice('oc') for _ in range(rng.randint(0, 7))] + ['o']
        for _ in range(12):
            cmd = rng.randint(0, 1)
            r = step(tab, cmd, q, rng.randint(1, 3), 3000)
            if cmd:
                want = 'HALT' if not q else q[1:]
            else:
                want = list(rule[q.count('c') & 1]) if not q else q[:-1] + list(rule[q.count('c') & 1])
            if not q and cmd == 0:
                want = r if r not in (None, 'HALT') else ['?']
            if r != want:
                return False
            if r == 'HALT':
                break
            q = r
    return True

def main():
    base = dict(T12A)
    seen = {}
    keys = [(s, b) for s in NAMES for b in (0, 1)]
    for (s, b) in keys:
        for e in ENTRIES:
            for i0 in ENTRIES:
                rows = dict(base)
                r = list(rows[s]); r[b] = e; rows[s] = tuple(r)
                r = list(rows['I']); r[0] = i0; rows['I'] = tuple(r)
                tab = parse_rows(rows)
                if not ok_pop(tab):
                    continue
                rule = push_rule(tab)
                if rule is None or None in rule:
                    continue
                if not verify(tab, rule):
                    continue
                key = rule
                seen.setdefault(key, []).append(f'{s}{b}={e} I0={i0}')
    for rule, who in sorted(seen.items(), key=lambda kv: -len(kv[1])):
        x0, x1 = rule
        c0, c1 = x0.count('c'), x1.count('c')
        tag = 'local' if (c0 - c1) % 2 else 'integrating'
        if len(x0) == len(x1):
            tag += ', equal length (affine)'
        print(f"even: o->{''.join(x0):6s} odd: o->{''.join(x1):6s}  [{tag}]  {len(who)} tables, e.g. {who[:3]}")

if __name__ == '__main__':
    main()
