# The boundary terms of the hand proof (zigzags §17): I (first wall 00) and c (last block), per cycle type.
#   python3 boundary.py N G     (as measure.py exh N G)
import sys, collections
sys.path.insert(0, __import__('os').path.dirname(__file__))
from lib import *
st = collections.Counter()
for I, H, x in gen(int(sys.argv[1]), int(sys.argv[2])):
    d = info(I, H, x)
    if d is None: continue
    t = d['typ']; ti = turninfo(I, H, x)
    if t in 'AC' and ti[0] == 'LC1*' and ti[2] >= 5: st[(t, 'LC1* g>=5: dI <= 0', d['dI'] <= 0)] += 1
    if t == 'C':
        if not d['rsea']: st[('C, R1 in U: dc <= 0', d['dc'] <= 0)] += 1
        elif not d['Ue']: st[('C, right sea, U all 11: dc <= -2', d['dc'] <= -2)] += 1
        else: st[('C, U empty', ti[0], 'dPhi <= 0', d['dphi'] <= 0)] += 1
    if t == 'D':
        st[('D: dI', 'F 11' if d['F'] == 1 else 'F 00', d['dI'])] += 1
        st[('D: dc', 'right sea' if d['rsea'] else 'R1 in U', d['dc'] <= (-2 if d['rsea'] else 0))] += 1
    if t in 'AB':
        u1 = d['units'][0][0]; j = d['j']
        if not d['Ue']: st[(t, 'U nonempty: dc = 0', d['dc'] == 0)] += 1
        else:
            L1, H1, I1, x1 = d['after']
            pred = 2 if (u1 == 'LB1' and j >= 2) else (cterm(L1, H1, I1, x1) + 2 if u1 == 'LB1' else 0)
            st[(t, 'U empty: dc as claimed', u1, 'j=1' if j == 1 else 'j>=2', d['dc'] == pred)] += 1
    if t == 'B': st[('B: dI', 'last', d['units'][-1][0], d['dI'])] += 1
for k in sorted(st, key=str): print(k, st[k])
