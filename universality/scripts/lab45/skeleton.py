"""Sixteen instructions in 4 states and 5 symbols: count, print b's from one-cell tokens, restore,
find the front. It cannot print a terminator."""
from tm import TM, Run
from std import std
TXT = """
A: g>bLA b>gLA X>cRB c>XLA d>bLA
B: g>gRA b>gRB X>cRB c>bLC d>-
C: g>bLC b>dRD X>XRC c>XLC d>gRB
D: g>-   b>dRC X>dRA c>-   d>-
"""
T = TM.parse("ABCD", "gbXcd", TXT, 'c')
print(std("ABCD", "cbXgd", TXT, 'c'))
# program, read leftwards from its right end: entry 1 = dd (prints bb), entry 2 = empty, entry 3 = dddd
prog = 'X' + 'dddd' + 'X' + '' + 'X' + 'dd' + 'X'
queue = 'bX' + 'bbbX' + 'bbX' + 'bX'
r = Run(T, list(prog+queue), len(prog), 'A')
print(0, r.show())
def stop(r, key): return key == ('D', 'X')
while True:
    res = r.run(10**6, stop)
    print(res, r.steps, r.show())
    if res != 'stop': break
