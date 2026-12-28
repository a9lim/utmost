#!/usr/bin/env python3
"""A trail table as a certificate of `lean/Utmost/Trail.lean`.

    trailcert.py FILE [LIMIT] > Out.lean      one machine a line, first field the spec
    trailcert.py --list FILE > PASS.tsv       which machines pass, on which side, by
                                              which check 2 (decidability/data/4x2-trail-pass.tsv)
    trailcert.py --emit PASS.tsv LEANROOT [CHUNK]
        the pass list as LEANROOT/Generated/Trail/Part<i>.lean, CHUNK machines each,
        for `lake build TrailBatch`

Notes: ../targets/4x2-trail.md. For each machine, the first side on which
`trail.py` finds a table and `trailground.py` passes check 2 gives a
`Utmost.Trail.Cert`: the blank half as a table of `Utmost/Typed.lean` with
the columns `nest` and `level` computed as `trailground.py` does, the wall
half as a `WTable`, each with the pairs of the walk, and the anchor bound.
Where neither side passes Typed's check 2, the first side whose table passes
the growth check of `trailgrow.py` gives a certificate with `grows := true`
and the columns `grow`, `rank` (a potential) and `stratum`, the cap and the
scale of `Utmost/Grow.lean`.
The file states for each machine that the checks pass, by `decide +kernel`,
and that the machine is decided. Nothing is proved here; Lean checks.
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from trail import find, BLANK, WALL, parse  # noqa: E402
from trailground import comps_of, ground  # noqa: E402
from trailgrow import ground2  # noqa: E402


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


def cert(s, side, grows=False):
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
    extra = ''
    if grows:
        why, nest2, g2, pot2, strat2, scale = ground2(s, cols=True)
        assert not why, why
        assert nest2 == nest
        cap = 6
        bgrow = [lean_list([str(g2.get((t, q), cap + 1)) for q in range(m)]) for t in blank]
        brank = [lean_list([str(pot2.get((t, q), 0)) for q in range(m)]) for t in blank]
        bstrat = [lean_list([str(strat2.get((t, q), 0)) for q in range(m)]) for t in blank]
        extra = '\n    grows := true\n    grow := %s\n    rank := %s' % (lean_list(bgrow), lean_list(brank))
        if any(v for v in strat2.values()):
            extra += '\n    stratum := %s' % lean_list(bstrat)
        extra += '\n    cap := %d\n    scale := %d' % (cap, scale)
    return ('{ left := %s\n    btb := ⟨%s,\n      %s,\n      %s,\n      %s,\n      %s⟩\n'
            '    btop := %s\n    K := %d\n    wtb := ⟨%s,\n      %s,\n      %s⟩\n    wtop := %s%s }') % (
        'true' if side == 'L' else 'false',
        lean_list(bstep), lean_list(bent), lean_list(bansl), lean_list(bnest), lean_list(blev),
        bool_list(btop), K, lean_list(wstep), lean_list(went), lean_list(wansl), bool_list(wtop), extra)


def classify(spec):
    """(side, check, search): the first side whose trail table passes Typed's
    check 2 ('typed'), else the first whose passes the growth check ('grow');
    None if neither side's does."""
    found = []
    for side in ('L', 'R'):
        s, why = find(spec, side, 120)
        if s is None:
            continue
        if not ground(s)[0]:
            return side, 'typed', s
        found.append((side, s))
    for side, s in found:
        if not ground2(s):
            return side, 'grow', s
    return None


def entry(spec, side, check, name, s=None):
    """A machine, its certificate, the kernel's check and the theorem."""
    if s is None:
        s, why = find(spec, side, 120)
        assert s is not None, (spec, side, why)
    return '\n\n'.join([
        machine_lean(spec, name),
        'def %s_cert : Trail.Cert %d 2 :=\n  %s' % (name, s.m, cert(s, side, check == 'grow')),
        'theorem %s_check : Trail.check %s %s_cert = true := by\n  decide +kernel' % (name, name, name),
        'theorem %s_decided : MachineDecidedBy %s (Trail.decide %s %s_cert) :=\n'
        '  Trail.decided %s_check' % (name, name, name, name, name)]) + '\n'


def walk_pass(path):
    here = os.path.dirname(os.path.abspath(__file__))
    p = os.path.join(here, '..', 'data', '4x2-walk-pass.tsv')
    return {line.split('\t')[0] for line in open(p)}


def list_main(path):
    walk = walk_pass(path)
    print('machine\tside\tcheck\tnot in walk')
    tally = {}
    for line in open(path):
        spec = line.split()[0]
        if spec == 'machine':
            continue
        c = classify(spec)
        key = c[1] if c else 'no'
        tally[key] = tally.get(key, 0) + 1
        if c:
            new = spec not in walk
            tally[key + (' new' if new else ' walk too')] = tally.get(key + (' new' if new else ' walk too'), 0) + 1
            print('%s\t%s\t%s\t%s' % (spec, c[0], c[1], 'new' if new else ''), flush=True)
    print(tally, file=sys.stderr)


def pass_rows(path):
    rows = []
    for line in open(path):
        f = line.rstrip('\n').split('\t')
        if f[0] != 'machine':
            rows.append((f[0], f[1], f[2]))
    return rows


def emit_main(path, root, chunk):
    rows = pass_rows(path)
    os.makedirs(os.path.join(root, 'Generated', 'Trail'), exist_ok=True)
    parts = []
    for j in range(0, len(rows), chunk):
        part = 'Part%d' % (j // chunk)
        parts.append(part)
        out = ['import Utmost.Trail', '', '/-!',
               'Emitted by `decidability/docket4x2/trailcert.py --emit` from rows %d to %d of '
               '`decidability/data/4x2-trail-pass.tsv`:\nthe trail family decides each machine, '
               'its certificate checked in the kernel.' % (j + 1, min(j + chunk, len(rows))),
               '-/', '', 'set_option maxRecDepth 100000', 'set_option maxHeartbeats 0', '',
               'namespace Generated.Trail.%s' % part, '', 'open Utmost', '']
        for i, (spec, side, check) in enumerate(rows[j:j + chunk]):
            out.append(entry(spec, side, check, 't%d' % (j + i + 1)))
        out.append('end Generated.Trail.%s' % part)
        open(os.path.join(root, 'Generated', 'Trail', part + '.lean'), 'w').write('\n'.join(out) + '\n')
    open(os.path.join(root, 'Generated', 'Trail.lean'), 'w').write(
        ''.join('import Generated.Trail.%s\n' % p for p in parts) +
        '\n/-! The %d machines of `decidability/data/4x2-trail-pass.tsv`, decided by the trail family. -/\n'
        % len(rows))
    print('%d machines in %d parts' % (len(rows), len(parts)), file=sys.stderr)


def main():
    if sys.argv[1] == '--list':
        return list_main(sys.argv[2])
    if sys.argv[1] == '--emit':
        return emit_main(sys.argv[2], sys.argv[3], int(sys.argv[4]) if len(sys.argv) > 4 else 50)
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
