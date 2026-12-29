#!/usr/bin/env python3
"""emit.py: a Lean certificate for Utmost.StepPotential from the survey's LP (steppot lane).

    python3 emit.py [--name NAME] [--side L|R] [--sign +1|-1] [--base B] MACHINE ...
    python3 emit.py --all-holes > Test.lean     (every open hole that has one, one namespace each)

For each machine it picks a side, a sign and the smallest base in 2, 3, 4 with a potential
(unless given), solves the LP exactly for the largest margin, scales kappa and the tape weight
to integers, and prints the table, the `Cert` and `theorem valid : Valid cert machine` (or
`machine.reflect` for side R) by `decide`, with the bound the certificate gives.
"""
import math, os, sys
from fractions import Fraction as F
import survey as S


def table(m, name):
    out = [f'/-- Standard-format TM (4, 2): `{m}` -/', f'def {name} : TM 4 2 where',
           '  trans q s := match q.val, s.val with']
    for q, p in enumerate(m.split('_')):
        for x in range(2):
            t = p[3 * x:3 * x + 3]
            if t[0] == '-':
                out.append(f'  | {q}, {x} => .halt')
            else:
                out.append(f'  | {q}, {x} => .step ⟨{t[0]}, by omega⟩ .{t[1]} ⟨{ord(t[2]) - 65}, by omega⟩')
    out.append('  | _, _ => .halt')
    return '\n'.join(out)


def find(m, side=None, sign=None, base=None):
    tm0 = S.parse(m)
    for b in ([base] if base else [2, 3, 4]):
        for sd in ([side] if side else ['L', 'R']):
            tm = tm0 if sd == 'L' else S.reflect(tm0)
            for c in ([sign] if sign else [1, -1]):
                r = S.best(tm, c, F(b))
                if r and r[0] > 0 and not r[2]:
                    return sd, c, b, r[0], r[1], tm
    return None


def cert(m, name, **kw):
    f = find(m, **kw)
    if f is None:
        return None
    sd, c, b, eps, kap, tm = f
    D = math.lcm(*[k.denominator for k in kap], eps.denominator)
    D = D * max(1, math.ceil(F(1) / (eps * D * b)))  # integer brackets <= -1
    K = [int(k * D) for k in kap]
    br = S.brackets(tm, c * D, b, [F(k) for k in K])
    assert all(b * v <= -1 and (b * v).denominator == 1 for v in br.values()), br
    phi = (0, D) if c == 1 else (D, 0)
    kmax = max(abs(k) for k in K)
    target = f'{name}' + ('' if sd == 'L' else '.reflect')
    word = 'low' if sd == 'L' else 'high'
    bound = (2 * D + 2 * kmax)
    lines = [table(m, name), '',
             f'/-- Side {sd}, tape weight {"+" if c == 1 else "-"}1 x {D}, base {b}, margin {eps} '
             f'(LP optimum); `{word}` bound {bound} * {b}^(L + 1). -/',
             f'def {name}Cert : StepPotential.Cert 4 2 where',
             f'  b := {b}',
             f'  phi s := if s.val = 0 then {phi[0]} else {phi[1]}',
             f'  kappa q := [{", ".join(f"({K[0]} : Int)" if i == 0 else str(k) for i, k in enumerate(K))}].getD q.val 0',
             f'  phiMax := {D}',
             f'  kMax := {kmax}', '',
             f'theorem {name}_valid : StepPotential.Valid {name}Cert {target} := by decide']
    return '\n'.join(lines)


def main():
    args = sys.argv[1:]
    kw, name = {}, None
    if args[:1] == ['--all-holes']:
        ms = [l.split()[0] for l in open(os.path.join(S.DATA, '4x2-holes-left.tsv'))
              if not l.startswith('#') and l.strip()]
        print('import Utmost.StepPotential\n\nopen Utmost\n')
        n = 0
        for i, m in enumerate(ms):
            t = cert(m, f'h{i}')
            if t:
                n += 1
                print(f'namespace H{i}\n\n{t}\n\nend H{i}\n')
        print(f'-- {n} certificates')
        return
    while args and args[0].startswith('--'):
        k, v, args = args[0], args[1], args[2:]
        if k == '--name': name = v
        elif k == '--side': kw['side'] = v
        elif k == '--sign': kw['sign'] = int(v)
        elif k == '--base': kw['base'] = int(v)
    for m in args:
        t = cert(m, name or 'machine', **kw)
        print(t if t else f'-- no step potential at base 2, 3 or 4 for {m}')


if __name__ == '__main__':
    main()
