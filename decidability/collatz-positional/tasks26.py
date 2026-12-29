# framings for the (2, 6) two-state ternary search; prints one argv line each
cases = {0: ([0,1,2],[3,4,5]), 1: ([1,2,3],[0,4,5]), 2: ([1,2,3],[4,0,5]), 3: ([1,2,3],[4,5,0])}
for cas, (P, Q) in cases.items():
    pres = [-1] + [s for s in [P[0]] + Q if s != 0]
    sufs = [-1] + [s for s in Q if s != 0]
    for c in (-1, 0, 1):
        for pre in pres:
            for suf in sufs:
                for hs in (0, -1):
                    print(6, cas, c, pre, suf, hs, 200, 30, 200)
