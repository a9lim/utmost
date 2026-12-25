"""Probe of the 16-instruction (4,5) skeleton: print the tape at every cycle boundary
(each time state A is entered from D, i.e. after D/X, and at the start)."""
import sys
sys.path.insert(0, __file__.rsplit('/', 2)[0] + '/lab45')
from tm import TM, Run
TXT = """
A: g>bLA b>gLA X>cRB c>XLA d>bLA
B: g>gRA b>gRB X>cRB c>bLC d>-
C: g>bLC b>dRD X>XRC c>XLC d>gRB
D: g>-   b>dRC X>dRA c>-   d>-
"""
T = TM.parse("ABCD", "gbXcd", TXT, 'c')
def probe(prog, queue, fuel=200000, maxcyc=12):
    r = Run(T, list(prog + queue), len(prog), 'A')
    print('start ', r.show())
    cyc = 0
    while cyc < maxcyc:
        res = r.run(fuel, lambda r, key: key == ('D', 'X'))
        print(f'{res:5s} {r.steps:7d} {r.show()[:160]}')
        if res != 'stop': break
        cyc += 1
if __name__ == '__main__':
    prog = 'X' + 'dddd' + 'X' + 'dd' + 'X' + '' + 'X' + 'dddddd' + 'X' + 'dd' + 'X'
    for q in sys.argv[1:] or ['bX', 'bbX', 'bbXbX', 'bbXbbXbX', 'bbbX', 'bb', 'b', '']:
        print('== queue', q)
        probe(prog, q)
