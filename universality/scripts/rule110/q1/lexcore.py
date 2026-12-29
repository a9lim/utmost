"""Lexicographic two-body ranking (finite/lex.py) on a model given by its
type set, and the neutral core it leaves.

    python3 -I lexcore.py CAT.pkl ... --types=T1,T2,...|--t2[+X,Y,...] [--drop='X + Y (a, b)' ...]

--t2 is T2 (T1 plus A_w12n21 and A_w4n12, the Q1 lane's model with an exact
order-2 potential); --t2+Bbar_w10n19 adds the cavity's missing type.  A rule
is in the model when its inputs and every product are in the type set (W
always is), as in lp3.py --allow.
"""
import os
import sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'finite'))
import lex                    # noqa: E402

T1 = ('A B Bbar Bhat C1 C2 C3 D1 D2 ' + ' '.join('E%d' % i for i in range(1, 17)) +
      ' Ebar F G1 G2 G4 G6 G7 H').split()
T2 = T1 + ['A_w12n21', 'A_w4n12']


def model_rules(pkls, types):
    allow = set(types) | {'W'}
    rules = lex.compound_rules(pkls)
    return [r for r in rules if {r[1], r[2]} | set(r[3]) <= allow]


if __name__ == '__main__':
    pk = [a for a in sys.argv[1:] if not a.startswith('--')]
    types = None
    for a in sys.argv[1:]:
        if a.startswith('--types='):
            types = a[8:].split(',')
        elif a.startswith('--t2'):
            types = T2 + ([x for x in a[5:].split(',') if x] if a.startswith('--t2+') else [])
    rules = model_rules(pk, types)
    drop = [a[7:] for a in sys.argv[1:] if a.startswith('--drop=')]
    if drop:
        # --drop='X + Y (a, b)' (the rule's printed head, up to '->'): leave
        # those class rules out, as exits
        heads = [d.strip() for d in drop]
        kept = [r for r in rules if r[0].split('->')[0].strip() not in heads]
        print('dropped %d rules: %s' % (len(rules) - len(kept), heads))
        rules = kept
    print('%d types, %d rules' % (len(types), len(rules)), flush=True)
    core = lex.run(rules)
    if core:
        print('NEUTRAL CORE (%d rules):' % len(core))
        for r in core:
            print('   ', r[0])
    else:
        print('ALL RULES RANKED: every evolution of the model is finite.')
