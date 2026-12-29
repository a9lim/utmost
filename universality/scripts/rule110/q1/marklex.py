"""lex.py's lexicographic two-body ranking on T2 + Bbar_w10n19 with the C3
cavity's objects marked by provenance (marked.py's lift): does every rule
but the marked cycle get ranked at some level?

    python3 -I marklex.py CAT.pkl ...
"""
import os
import sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'finite'))
sys.path.insert(0, HERE)
import lex                    # noqa: E402
import lexcore                # noqa: E402
import marked                 # noqa: E402

if __name__ == '__main__':
    pk = sys.argv[1:]
    rules0 = lexcore.model_rules(pk, lexcore.T2 + ['Bbar_w10n19'])
    rules, cyc = marked.lift(rules0)
    print('%d marked rules, cycle %d' % (len(rules), len(cyc)), flush=True)
    core = lex.run(rules)
    print('NEUTRAL CORE (%d rules), of them in the marked cycle: %d' % (len(core), sum(r[0] in cyc for r in core)))
    for r in core:
        print('   ', r[0], '(cycle)' if r[0] in cyc else '')
