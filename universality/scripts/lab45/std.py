from tm import TM
def std(states, order, text, blank):
    T = TM.parse(states, order, text, blank)
    assert order[0] == blank
    out = []
    for s in states:
        row = ''
        for y in order:
            r = T.rules.get((s, y))
            row += '---' if r is None else f"{order.index(r[0])}{r[1]}{r[2]}"
        out.append(row)
    return '_'.join(out), T.count()
U20 = """
A: g>bLA b>gLA X>cRB c>XLA d>bLA
B: g>gRA b>gRB X>cRB c>bLC d>-
C: g>bLC b>dRE X>XRC c>XLC d>bLD
D: g>gRB b>gRD X>cRD c>XLC d>-
E: g>-   b>gRC X>gRA c>-   d>-
"""
print('U20', *std('ABCDE', 'cbXgd', U20, 'c'))
V = """
A: g>bLA b>gLA X>cRB c>XLA d>bLA
B: g>gRA b>gRB X>cRB c>bLC d>-
C: g>bLC b>%s X>XRC c>XLC d>bLD
D: g>gRB b>gRD X>cRD c>XLC d>-
"""
print('noE dRB', *std('ABCD', 'cbXgd', V % 'dRB', 'c'))
print('noE gRA', *std('ABCD', 'cbXgd', V % 'gRA', 'c'))
Z = """
P: u>lLP M>mLP l>uRU m>MRS t>-
U: l>uRU m>MRU t>lLP u>lLP M>-
S: l>uRS m>MRS t>mLP u>lLP M>MRW
W: u>uRW M>MRW t>tLP l>-   m>-
"""
# rename states P,U,S,W -> A,B,C,D for the standard format
Z2 = Z.replace('P','A').replace('U','B').replace('S','C').replace('W','D')
print('shuttle', *std('ABCD', 'tulMm', Z2, 't'))
N = """
A: b>gLA g>dLA d>dLA c>XLA X>cRB
B: d>dRB X>cRB g>gRA b>bRB c>bLC
C: c>XLC b>bLC g>gLC d>dLD X>-
D: X>cRD c>XLC b>bRD g>gRD d>dRD
"""
print('nondestr', *std('ABCD', 'cbXgd', N, 'c'))
