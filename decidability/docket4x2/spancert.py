#!/usr/bin/env python3
"""Potentials that never rise, for `Utmost/Span.lean` (`../targets/4x2-span.md`).

    spancert.py --search MACHINES CERTS [FEATS ...]
        for each machine of MACHINES (one standard string a line, first column), the first
        feature set (default: w1,r3 w2,r3 w3,r3 w2,r3,c2) whose LP has a solution: an integral
        potential by MILP, checked exactly as Lean checks it and by simulation, appended to CERTS
    spancert.py --emit CERTS PROVED ROOT
        ROOT/Generated/M4N2Span/Span<code>.lean for each certificate, ROOT/SpanBatch.lean
        importing them, and PROVED (machine, decider, theorem, module)
    spancert.py --check CERTS
        the exact check and the simulation again, on every certificate of CERTS

The potential (`Utmost.Span`): side automata read each half-tape from its far end toward the
head; a cell x whose far side is in state a weighs w(a, x), 0 for a blank in state 0 and at
least 1 otherwise; each class (left state, machine state, head symbol, right state) has a number
g; the value of a configuration is the weights of both halves plus g of its class. The search
asks the value not to rise at any step, one inequality per class transition, and every class
transition is made by real configurations, so the LP is exact for the shape: no solution means
no potential over those automata.

A feature set names the automaton, the same on both sides: a flag "something nonblank read",
and once it is up the product of
  wK  the last K cells read             cP  cells read since the first nonblank, mod P
  rP  the current run of 1s, mod P      zP  the current run of 0s, mod P
Two symbols only. Needs scipy (HiGHS) for --search; --emit and --check need nothing.
"""
import os
import random
import sys

M_, N_ = 4, 2


def parse(spec):
    T = {}
    for q, row in enumerate(spec.split('_')):
        for s in range(N_):
            c = row[3 * s:3 * s + 3]
            T[q, s] = None if c[0] == '-' else (int(c[0]), 1 if c[1] == 'R' else -1, ord(c[2]) - 65)
    return T


def code(spec):
    """`TM.code` (`Utmost/Cell.lean`), `Table::index` in `src/enumerate.rs`."""
    acc = 0
    for row in spec.split('_'):
        for s in range(N_):
            c = row[3 * s:3 * s + 3]
            v = 0 if c[0] == '-' else (2 * int(c[0]) + (1 if c[1] == 'R' else 0)) * M_ + (ord(c[2]) - 65) + 1
            acc = acc * (2 * M_ * N_ + 1) + v
    return acc


def make_dfa(feats):
    """States numbered from 0 (nothing nonblank read) by breadth-first search; table d[a*2+x]."""
    def f0(f):
        k, p = f[0], int(f[1:])
        return (0,) * p if k == 'w' else 0

    def fs(f, v, x):
        k, p = f[0], int(f[1:])
        if k == 'w':
            return ((x,) + v)[:p]
        if k == 'c':
            return (v + 1) % p
        if k == 'r':
            return (v + 1) % p if x == 1 else 0
        if k == 'z':
            return (v + 1) % p if x == 0 else 0
        raise ValueError(f)

    def step(st, x):
        if st is None:
            if x == 0:
                return None
            st = tuple(f0(f) for f in feats)
        return tuple(fs(f, v, x) for f, v in zip(feats, st))

    states = [None]
    idx = {None: 0}
    d = []
    i = 0
    while i < len(states):
        for x in range(N_):
            t = step(states[i], x)
            if t not in idx:
                idx[t] = len(states)
                states.append(t)
            d.append(idx[t])
        i += 1
    return len(states), d


def transitions(T, kL, dL, kR, dR):
    """Every class transition between classes, with the cells gained and lost:
    (src class, dst class, (side, state, sym) gained, (side, state, sym) lost)."""
    out = []
    for a in range(kL):
        for q in range(M_):
            for s in range(N_):
                act = T[q, s]
                if act is None:
                    continue
                w, dr, q2 = act
                for b in range(kR):
                    for x in range(N_):
                        if dr == 1:
                            src = (a, q, s, dR[b * N_ + x])
                            dst = (dL[a * N_ + w], q2, x, b)
                            out.append((src, dst, ('L', a, w), ('R', b, x)))
                        else:
                            src = (dL[a * N_ + x], q, s, b)
                            dst = (a, q2, x, dR[b * N_ + w])
                            out.append((src, dst, ('R', b, w), ('L', a, x)))
    return out


def search_one(spec, feats):
    import numpy as np
    from scipy.optimize import milp, LinearConstraint, Bounds
    from scipy.sparse import lil_matrix
    T = parse(spec)
    kL, dL = make_dfa(feats)
    kR, dR = kL, dL
    var = {}

    def v(key):
        if key not in var:
            var[key] = len(var)
        return var[key]
    for a in range(kL):
        for x in range(N_):
            v(('L', a, x))
    for b in range(kR):
        for x in range(N_):
            v(('R', b, x))
    trans = transitions(T, kL, dL, kR, dR)
    for src, dst, _, _ in trans:
        v(('g',) + src)
        v(('g',) + dst)
    A = lil_matrix((len(trans), len(var)))
    for i, (src, dst, gain, loss) in enumerate(trans):
        for key, c in ((gain, 1), (loss, -1), (('g',) + dst, 1), (('g',) + src, -1)):
            A[i, v(key)] += c
    nv = len(var)
    lb = np.zeros(nv)
    ub = np.full(nv, np.inf)
    cost = np.zeros(nv)
    for key, j in var.items():
        if key[0] in 'LR':
            if key[1] == 0 and key[2] == 0:
                ub[j] = 0
            else:
                lb[j] = 1
            cost[j] = 1
        else:
            cost[j] = 1e-3
    res = milp(cost, constraints=LinearConstraint(A.tocsr(), -np.inf, 0),
               integrality=np.ones(nv), bounds=Bounds(lb, ub), options={'time_limit': 120})
    if res.status != 0 or res.x is None:
        return None
    x = [int(round(t)) for t in res.x]
    wL = [x[var[('L', a, s)]] for a in range(kL) for s in range(N_)]
    wR = [x[var[('R', b, s)]] for b in range(kR) for s in range(N_)]
    g = [0] * (kL * M_ * N_ * kR)
    for key, j in var.items():
        if key[0] == 'g':
            a, q, s, b = key[1:]
            g[((a * M_ + q) * N_ + s) * kR + b] = x[j]
    return {'spec': spec, 'feats': ','.join(feats), 'kL': kL, 'kR': kR, 'dL': dL, 'dR': dR,
            'wL': wL, 'wR': wR, 'g': g}


def check_exact(c):
    """`Utmost.Span.check` with an empty marked set, in Python."""
    T = parse(c['spec'])
    kL, kR, dL, dR, wL, wR, g = c['kL'], c['kR'], c['dL'], c['dR'], c['wL'], c['wR'], c['g']
    assert len(dL) == kL * N_ and len(dR) == kR * N_ and len(g) == kL * M_ * N_ * kR
    assert all(0 <= t < kL for t in dL) and all(0 <= t < kR for t in dR)
    assert dL[0] == 0 and dR[0] == 0 and wL[0] == 0 and wR[0] == 0
    for a in range(kL):
        for x in range(N_):
            if (a, x) != (0, 0):
                assert dL[a * N_ + x] != 0 and wL[a * N_ + x] >= 1, ('shape L', a, x)
    for b in range(kR):
        for x in range(N_):
            if (b, x) != (0, 0):
                assert dR[b * N_ + x] != 0 and wR[b * N_ + x] >= 1, ('shape R', b, x)
    assert min(g) >= 0

    def G(cl):
        a, q, s, b = cl
        return g[((a * M_ + q) * N_ + s) * kR + b]

    def W(cell):
        side, a, x = cell
        return (wL if side == 'L' else wR)[a * N_ + x]
    for src, dst, gain, loss in transitions(T, kL, dL, kR, dR):
        assert W(gain) + G(dst) <= W(loss) + G(src), ('rise', src, dst)
    return True


def value(c, q, left, s, right):
    def side(w, d, half):
        tot = a = 0
        for x in reversed(half):
            tot += w[a * N_ + x]
            a = d[a * N_ + x]
        return tot, a
    pl, a = side(c['wL'], c['dL'], left)
    pr, b = side(c['wR'], c['dR'], right)
    return pl + pr + c['g'][((a * M_ + q) * N_ + s) * c['kR'] + b]


def check_sim(c, trials=2000, seed=1):
    """Random configurations, run: the value never rises and bounds the trimmed half-tapes."""
    T = parse(c['spec'])
    rnd = random.Random(seed)

    def trimmed(h):
        h = list(h)
        while h and h[-1] == 0:
            h.pop()
        return len(h)
    for _ in range(trials):
        left = [rnd.randint(0, 1) for _ in range(rnd.randint(0, 16))] + [0] * rnd.randint(0, 3)
        right = [rnd.randint(0, 1) for _ in range(rnd.randint(0, 16))] + [0] * rnd.randint(0, 3)
        q, s = rnd.randrange(M_), rnd.randint(0, 1)
        val = value(c, q, left, s, right)
        for _ in range(20000):
            assert val >= trimmed(left) + trimmed(right)
            act = T[q, s]
            if act is None:
                break
            w, d, q = act
            if d == 1:
                left = [w] + left
                s, right = (right[0], right[1:]) if right else (0, [])
            else:
                right = [w] + right
                s, left = (left[0], left[1:]) if left else (0, [])
            v2 = value(c, q, left, s, right)
            assert v2 <= val
            val = v2
    return True


COLS = ('spec', 'feats', 'kL', 'kR', 'dL', 'dR', 'wL', 'wR', 'g')


def write_cert(f, c):
    f.write('\t'.join(','.join(map(str, c[k])) if isinstance(c[k], list) else str(c[k]) for k in COLS) + '\n')


def read_certs(path):
    out = []
    for line in open(path):
        if not line.strip() or line.startswith('#'):
            continue
        p = line.rstrip('\n').split('\t')
        c = dict(zip(COLS, p))
        c['kL'], c['kR'] = int(c['kL']), int(c['kR'])
        for k in ('dL', 'dR', 'wL', 'wR', 'g'):
            c[k] = [int(t) for t in c[k].split(',')]
        out.append(c)
    return out


def lean_list(xs):
    return '[' + ', '.join(map(str, xs)) + ']'


def module_text(c, mod):
    spec, k = c['spec'], code(c['spec'])
    return f"""import Utmost.Span
import Utmost.Cell

/-!
# `{spec}` is decided by a potential that never rises

A certificate of `Utmost/Span.lean`: side automata that read each half-tape from its far end
(`{c['feats']}`: the features of `decidability/docket4x2/spancert.py`, {c['kL']} states a side), an
empty closed set, and cell weights and class numbers under which no step raises the value.
Emitted by `python3 decidability/docket4x2/spancert.py --emit` from
`decidability/data/4x2-span-certs.txt`.
-/

namespace {mod}

/-- `{spec}`, the machine of code {k}. -/
def machine : Utmost.TM 4 2 := Utmost.TM.ofCode 4 2 {k}

/-- The side automata, with nothing marked. -/
def sides : Utmost.Mitm :=
  Utmost.Mitm.ofTables 4 2 {c['kL']} {c['kR']}
    {lean_list(c['dL'])}
    {lean_list(c['dR'])}
    0

/-- Cell weights and class numbers. -/
def pot : Utmost.Span.Pot :=
  Utmost.Span.Pot.ofTables 4 2 {c['kR']}
    {lean_list(c['wL'])}
    {lean_list(c['wR'])}
    {lean_list(c['g'])}

theorem check : Utmost.Span.check sides pot machine = true := by
  decide +kernel

/-- Run `machine` for as many steps as there are configurations of value at most the value at
    the start. -/
def decider : Fin 4 → Utmost.Tape 2 → Bool :=
  Utmost.Span.decide sides pot machine

/-- `{spec}` halts from a configuration exactly when `decider` says so. -/
theorem decided : Utmost.MachineDecidedBy machine decider :=
  Utmost.Span.machineDecidedBy check

end {mod}
"""


def main(argv):
    if argv[:1] == ['--search']:
        machines = [l.split()[0] for l in open(argv[1]) if l.strip() and not l.startswith('#')]
        fsets = [f.split(',') for f in (argv[3:] or ['w1,r3', 'w2,r3', 'w3,r3', 'w2,r3,c2'])]
        done = set()
        if os.path.exists(argv[2]):
            done = {c['spec'] for c in read_certs(argv[2])}
        with open(argv[2], 'a') as f:
            for spec in machines:
                if spec in done:
                    continue
                for fs in fsets:
                    c = search_one(spec, fs)
                    if c is not None:
                        check_exact(c)
                        check_sim(c)
                        write_cert(f, c)
                        f.flush()
                        print(spec, 'potential', c['feats'], flush=True)
                        break
                else:
                    print(spec, 'none', flush=True)
    elif argv[:1] == ['--emit']:
        certs, proved, root = read_certs(argv[1]), argv[2], argv[3]
        os.makedirs(os.path.join(root, 'Generated', 'M4N2Span'), exist_ok=True)
        mods = []
        with open(proved, 'w') as p:
            for c in certs:
                check_exact(c)
                mod = f"Generated.M4N2Span.Span{code(c['spec'])}"
                with open(os.path.join(root, *mod.split('.')) + '.lean', 'w') as f:
                    f.write(module_text(c, mod))
                mods.append(mod)
                p.write(f"{c['spec']}\t{mod}.decider\t{mod}.decided\t{mod}\n")
        with open(os.path.join(root, 'SpanBatch.lean'), 'w') as f:
            f.write(''.join(f'import {m}\n' for m in mods))
            f.write("""
/-!
Root of the Lake target `SpanBatch`: the holes of `decidability/data/4x2-span-certs.txt`,
each decided by a potential that never rises and so bounds the tape (`Utmost/Span.lean`,
`decidability/targets/4x2-span.md`). The modules under `Generated/M4N2Span/` are not in the
repository; write them with
`python3 decidability/docket4x2/spancert.py --emit decidability/data/4x2-span-certs.txt decidability/data/4x2-span-proved.tsv lean`.
-/
""")
            f.write(''.join(f'\n#print axioms {m}.decided' for m in mods) + '\n')
    elif argv[:1] == ['--check']:
        for c in read_certs(argv[1]):
            print(c['spec'], check_exact(c) and check_sim(c))
    else:
        print(__doc__)


if __name__ == '__main__':
    main(sys.argv[1:])
