from tm import TM, Run
S = 'ABCDE'; Y = 'gbXcd'
U20 = TM.parse(S, Y, """
A: g>bLA b>gLA X>cRB c>XLA d>bLA
B: g>gRA b>gRB X>cRB c>bLC d>-
C: g>bLC b>dRE X>XRC c>XLC d>bLD
D: g>gRB b>gRD X>cRD c>XLC d>-
E: g>-   b>gRC X>gRA c>-   d>-
""", 'c')
def F(k): return 'X' + 'dg'*(k+1)
def slot(w, ks):
    return 'X'*(w-len(ks)) + ''.join(F(k) for k in reversed(ks))
def bank(slots):  # list of (w, ks), slot 0 first
    return 'dd' + ''.join(slot(w, ks) for (w, ks) in reversed(slots)) + 'X'
if __name__ == '__main__':
    P = bank([(2, []), (2, [2]), (4, [2, 9])])
    data = 'bXbXbbbX'
    print(len(P), len(P)+len(data))
    r = Run(U20, P + data, len(P), 'A')
    n = 0
    def stop(r, key): return key == ('E', 'X')
    while True:
        res = r.run(10**7, stop)
        print(res, r.steps, r.show())
        if res != 'stop': break
    print(U20.count())
