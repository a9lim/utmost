#!/usr/bin/env python3
"""A trail table as a certificate of `lean/Utmost/Trail.lean`.

    trailcert.py FILE [LIMIT] > Out.lean     one machine a line, first field the spec

Notes: ../targets/4x2-trail.md. For each machine, the first side on which
`trail.py` finds a table and `trailground.py` passes check 2 gives a
`Utmost.Trail.Cert`: the blank half as a table of `Utmost/Typed.lean` with
the columns `nest` and `level` computed as `trailground.py` does, the wall
half as a `WTable`, each with the pairs of the walk, and the anchor bound.
The file states for each machine that the checks pass, by `decide +kernel`,
and that the machine is decided. Nothing is proved here; Lean checks.
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from trail import find, BLANK, WALL, parse  # noqa: E402
from trailground import comps_of, ground  # noqa: E402


def machine_lean(spec, name):
    T = parse(spec)
    m = len(spec.split('_'))
    lines = ['/-- Standard-format TM (%d, 2): `%s` -/' % (m, spec),
             'def %s : Utmost.TM %d 2 where' % (name, m),
             '  trans q s := match q.val, s.val with']
    for q in range(m):
        for s in range(2):
            a = T[(q, s)]
            if a is None:
                lines.append('  | %d, %d => .halt' % (q, s))
            else:
                lines.append('  | %d, %d => .step ⟨%d, by omega⟩ .%s ⟨%d, by omega⟩' % (
                    q, s, a[0], 'L' if a[1] < 0 else 'R', a[2]))
    lines.append('  | _, _ => .halt')
    return '\n'.join(lines)


def anchor_steps(T, q):
    """Steps of the visit in state q to the empty word, blanks beyond, until
    it halts or steps back; None if it does not within the cap."""
    tape, pos = [0], 0
    for k in range(1, 20001):
        if pos == len(tape):
            tape.append(0)
        a = T[(q, tape[pos])]
        if a is None:
            return k
        tape[pos] = a[0]
        pos += a[1]
        q = a[2]
        if pos < 0:
            return k
    return None


def lean_list(xs):
    return '[' + ', '.join(xs) + ']'


def opt(v):
    return 'none' if v is None else 'some %d' % v


def cert(s, side):
    m = s.m
    used = sorted({t for (t, _) in s.step} | {t for (_, t) in s.step.items()} |
                  {t for (t, _) in s.ans} | {t for (_, t) in s.good} | {0, 1} |
                  {a[2] for a in s.ans.values() if a[0] == 'R'})
    blank = [t for t in used if s.reps[t][0] == BLANK]
    wall = [t for t in used if s.reps[t][0] == WALL]
    blank.remove(0)
    blank.insert(0, 0)
    wall.remove(1)
    wall.insert(0, 1)
    bi = {t: i for i, t in enumerate(blank)}
    wi = {t: i for i, t in enumerate(wall)}
    _, _, _, _ = ground(s)  # the same columns, recomputed below
    comps = comps_of(s)
    keys = {(c['t'], c['q']) for c in comps}
    g = set()
    while True:
        add = {(c['t'], c['q']) for c in comps if c['ans'][0] == 'R' and (c['t'], c['q']) not in g and
               (any(cl in g for cl in c['calls']) or (c['x'] == 0 and c['t0'] == 0 and c['cell'] != 0))}
        if not add:
            break
        g |= add
    level = {k for k in keys if k not in g}
    nest = {}
    while True:
        add = {}
        for k in keys:
            if k in nest:
                continue
            best = 0
            for c in comps:
                if (c['t'], c['q']) != k:
                    continue
                if c['ans'][0] == 'N' or not c['calls']:
                    continue
                if any(cl not in nest for cl in c['calls']):
                    best = None
                    break
                best = max(best, 1 + max(nest[cl] for cl in c['calls']))
            if best is not None:
                add[k] = best
        if not add:
            break
        nest.update(add)

    def bans(a):
        if a[0] == 'H':
            return '.halts'
        if a[0] == 'N':
            return '.never'
        return '.returns %d %d' % (a[1], bi[a[2]])

    def wans(a):
        if a[0] == 'H':
            return '.halts'
        if a[0] == 'N':
            return '.never'
        if a[0] == 'E':
            return '.escapes'
        return '.returns %d %d' % (a[1], wi[a[2]])

    bstep, bent, bansl, bnest, blev = [], [], [], [], []
    for t in blank:
        bstep.append(lean_list([opt(bi[s.step[(t, x)]] if (t, x) in s.step else None) for x in (0, 1)]))
        bent.append(lean_list(['true' if (t, q) in s.ans else 'false' for q in range(m)]))
        bansl.append(lean_list([bans(s.ans[(t, q)]) if (t, q) in s.ans else '.never' for q in range(m)]))
        bnest.append(lean_list([opt(nest.get((t, q))) for q in range(m)]))
        blev.append(lean_list(['true' if (t, q) in level else 'false' for q in range(m)]))
    wstep, went, wansl = [], [], []
    for t in wall:
        wstep.append(lean_list([opt(wi[s.step[(t, x)]] if (t, x) in s.step else None) for x in (0, 1)]))
        went.append(lean_list(['true' if (t, q) in s.ans else 'false' for q in range(m)]))
        wansl.append(lean_list([wans(s.ans[(t, q)]) if (t, q) in s.ans else '.never' for q in range(m)]))
    btop = [False] * (len(blank) * m)
    wtop = [False] * (len(wall) * m)
    for (q, t) in s.good:
        if t in bi:
            btop[bi[t] * m + q] = True
        else:
            wtop[wi[t] * m + q] = True
    K = 1
    for q in range(m):
        if (0, q) in s.ans and s.ans[(0, q)][0] != 'N':
            k = anchor_steps(s.T, q)
            K = max(K, k)
    bool_list = lambda bs: lean_list(['true' if b else 'false' for b in bs])
    return ('{ left := %s\n    btb := ⟨%s,\n      %s,\n      %s,\n      %s,\n      %s⟩\n'
            '    btop := %s\n    K := %d\n    wtb := ⟨%s,\n      %s,\n      %s⟩\n    wtop := %s }') % (
        'true' if side == 'L' else 'false',
        lean_list(bstep), lean_list(bent), lean_list(bansl), lean_list(bnest), lean_list(blev),
        bool_list(btop), K, lean_list(wstep), lean_list(went), lean_list(wansl), bool_list(wtop))


def main():
    path = sys.argv[1]
    limit = int(sys.argv[2]) if len(sys.argv) > 2 else 10 ** 9
    out = ['import Utmost.Trail', '', 'namespace TrailCerts', '', 'open Utmost', '']
    n = 0
    for line in open(path):
        spec = line.split()[0]
        for side in ('L', 'R'):
            s, why = find(spec, side, 120)
            if s is None or ground(s)[0]:
                continue
            name = 'm%d' % n
            out.append(machine_lean(spec, name))
            out.append('')
            out.append('def %s_cert : Trail.Cert %d 2 :=\n  %s' % (name, s.m, cert(s, side)))
            out.append('')
            out.append('theorem %s_check : Trail.check %s %s_cert = true := by\n  decide +kernel' % (
                name, name, name))
            out.append('')
            out.append('theorem %s_decided : MachineDecidedBy %s (Trail.decide %s %s_cert) :=\n'
                       '  Trail.decided %s_check' % (name, name, name, name, name))
            out.append('')
            n += 1
            break
        if n >= limit:
            break
    out.append('end TrailCerts')
    print('\n'.join(out))


if __name__ == '__main__':
    main()
