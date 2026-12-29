import sys, itertools
from s4iter import step, trim
def fullparse(r):
    """Greedy parse of the whole word into tokens: ('B',a), ('Z',), ('T',b); ends with ('end',kind)."""
    R = list(r) + [0] * 12; i = 0; toks = []
    while True:
        if i >= len(r) and all(x == 0 for x in R[i:]): toks.append(('end', 'blank')); return toks
        w = R[i:i + 3]
        if w == [0, 0, 0]: toks.append(('Z',)); i += 3; continue
        if w == [0, 1, 0]: toks.append(('B', 0)); i += 3; continue
        if R[i] == 1:
            a = 0
            while R[i + a] == 1: a += 1
            if i + a >= len(R) - 3: R += [0] * 12
            nxt = R[i + a:i + a + 3]
            if nxt[:2] == [0, 0]: toks.append(('T', a, i + a + 2 > len(r))); i += a + 2; continue
            if nxt == [0, 1, 0]: toks.append(('B', a)); i += a + 3; continue
            toks.append(('end', 'stuck')); return toks
        toks.append(('end', 'stuck')); return toks
