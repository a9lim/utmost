"""Follow every unsettled class of a fullcat pickle much longer: does it
settle into catalog products, or keep emitting (a gun)?

python3 -I unsettled.py CAT.pkl [T]
"""
import os
import pickle
import sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'swap'))
sys.path.insert(0, os.path.join(HERE, '..', 'literature'))
import st          # noqa: E402
import lib2        # noqa: E402,F401
import hreg        # noqa: E402,F401
import catalog     # noqa: E402

d = pickle.load(open(sys.argv[1], 'rb'))
T = int(sys.argv[2]) if len(sys.argv) > 2 else 6000
for (x, y), seen in d['data'].items():
    for c, (v1, v2, o, ok) in sorted(seen.items()):
        if ok:
            continue
        outs = []
        for TT in (T, 2 * T):
            out, ok2 = catalog.collide([(x, v1), (y, v2)], TT, check=600)
            outs.append((' '.join(n for n, v in out), ok2, len(out)))
        print('%-5s + %-5s class %-10s  T=%d: %s%s | T=%d: %s%s' % (
            x, y, c, T, outs[0][0], '' if outs[0][1] else ' [U]',
            2 * T, outs[1][0], '' if outs[1][1] else ' [U]'), flush=True)
