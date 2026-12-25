"""Tokens that are never destroyed: a token is a d with a delimiter on its left; the mark on that
delimiter says whether the token was used. All 20 entries are spent before the front is found."""
from tm import TM, Run
T = TM.parse("ABCD", "gbXcd", """
A: b>gLA g>dLA d>dLA c>XLA X>cRB
B: d>dRB X>cRB g>gRA b>bRB c>bLC
C: c>XLC b>bLC g>gLC d>dLD X>-
D: X>cRD c>XLC b>bRD g>gRD d>dRD
""", 'c')
print(T.count(), 'instructions (C/X left as the halt)')
prog = 'XXdXdXXdX'
for q in ['bXbbbX', 'bbXbX', 'bbbXbX']:
    r = Run(T, list(prog+q), len(prog), 'A')
    res = r.run(100000)
    print(q, '->', res, r.steps, r.show())
