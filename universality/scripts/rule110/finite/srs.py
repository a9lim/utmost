"""Write a clean collision model as a string rewriting system (TPDB format).

A configuration read left to right is a word over the object types, W
last.  An event rewrites an adjacent approaching pair: x y -> P (every
catalogued class of the pair is one rule, so the system is the type-level
over-approximation: termination of the SRS implies every clean evolution
of the model is finite, whatever the phases).  The potentials of lp3.py
are polynomial interpretations of this system and certify a polynomial
bound on derivation length; matrix interpretations, RPO/KBO and
dependency pairs (TTT2, AProVE, Matchbox) can certify termination with
exponential derivations, which the dilute model has.

python3 -I srs.py strict|dilute|compound CAT.pkl ... [--allow=T1,...] > model.srs
"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import lp2      # noqa: E402
import lex      # noqa: E402

mode = sys.argv[1]
allow, pk = None, []
for a in sys.argv[2:]:
    if a.startswith('--allow='):
        allow = set(a[8:].split(',')) | {'W'}
    else:
        pk.append(a)
rules = lex.compound_rules(pk) if mode == 'compound' else lp2.rules_of(mode, pk)
if allow:
    rules = [r for r in rules if {r[1], r[2]} | set(r[3]) <= allow]
seen = set()
print('(COMMENT Rule 110 clean collisions, %s model, from %s)' % (mode, ' '.join(os.path.basename(p) for p in pk)))
print('(RULES')
for name, x, y, prods in rules:
    key = (x, y, tuple(prods))
    if key in seen:
        continue
    seen.add(key)
    print('  %s %s -> %s' % (x, y, ' '.join(prods)))
print(')')
