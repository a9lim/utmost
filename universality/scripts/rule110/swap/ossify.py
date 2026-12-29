"""Append: a train of single A's (data) against a row of E4 blanks.
Every placement of the train's spacing (phase, gap) and the blanks'
spacing; keeps those where every blank becomes one Ebar and nothing else
comes out (no A survives, nothing stationary).
python3 ossify.py Q [M]   (Q data A's, M blanks, default M = Q)"""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import st, lib2, catalog

def run(q, m, ja, ga, jb, gb, lead=60):
    spec = [('A', 0, 0)] + [('A', ja, ga)] * (q - 1)
    spec += [('E4', jb, lead)] + [('E4', jb, gb)] * (m - 1)
    items, t0 = st.chain(spec)
    span = items[-1][1][1] - items[0][1][1]
    out, ok = catalog.collide(items, int(span / 0.9) + 900)
    return items, out, ok

if __name__ == '__main__':
    q = int(sys.argv[1]); m = int(sys.argv[2]) if len(sys.argv) > 2 else q
    good = []
    for ja in range(3):
        for ga in range(16, 30):
            for jb in range(15):
                for gb in range(14, 28):
                    items, out, ok = run(q, m, ja, ga, jb, gb)
                    names = [n for n, v in out]
                    if ok and names == ['Ebar'] * m:
                        good.append((ja, ga, jb, gb, out))
    print(len(good), 'good placements')
    for g in good[:40]:
        print(g[:4], [v for n, v in g[4]])
