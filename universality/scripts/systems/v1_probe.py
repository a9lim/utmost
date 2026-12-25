"""Probe of the marked-append variant (B/c = gLC): tape at each exit to A (after D/X)."""
import sys
sys.path.insert(0, __file__.rsplit('/', 2)[0] + '/lab45')
from tm import TM, Run
TXT = """
A: g>bLA b>gLA X>cRB c>XLA d>bLA
B: g>gRA b>gRB X>cRB c>gLC d>-
C: g>bLC b>dRD X>XRC c>XLC d>gRB
D: g>-   b>dRC X>dRA c>-   d>-
"""
T = TM.parse("ABCD", "gbXcd", TXT, 'c')
def probe(prog, queue, fuel=100000, maxcyc=10):
    r = Run(T, list(prog + queue), len(prog), 'A')
    print('start ', r.show())
    for cyc in range(maxcyc):
        res = r.run(fuel, lambda r, key: key == ('D', 'X'))
        print(f'{res:5s} {r.steps:7d} {r.show()[:170]}')
        if res != 'stop': break
if __name__ == '__main__':
    progs = {'p1': 'X' + 'dd' + 'X' + '' + 'X' + 'dd' + 'X' + 'dd' + 'X' + '' + 'X' + 'dd' + 'X',
             'p2': 'XX' + 'dd' + 'X' + 'dd' + 'X' + 'dd' + 'X' + '' + 'X' + '' + 'X'}
    for name, prog in progs.items():
        for q in ['bX', 'bXbX', 'bbbX', 'bXbbbXbX']:
            print('==', name, 'queue', q)
            probe(prog, q)
