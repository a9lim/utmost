import sys
from segctx import seg
from tr import parse
N="ABCDEF"
L=[("M1",0,0,"0RA0RB_1LC1RB_1RF0LD_0LA1LE_0LC1LD_0RB1RD"),("M2",0,0,"1LC0RB_1LF1RA_0RE0LD_0LA1LE_0LF0RA_1LD1LB"),("M3",0,0,"0RA0RB_1LF1RC_1LD0RB_0LF0LE_0LA1LD_1LE1LB")]
for s in "1RF0LB_0LC1LE_0RC0RD_1LA1RD_0LA1LB_0RD1RB 1RD0LB_0LC1LE_0RC0RD_1LA1RD_1LF1LB_0RF1RC 0LB1RA_1RB1RC_1LD1LF_0RA0LE_0RD1LE_0LB0LF 0LB1RA_1RB1RC_1LD1LF_0RA0LE_0RD1LE_0LD0LF 0RB1LA_1LB1LC_1RD1RF_0LA0RE_0LD1RE_0RB0RF 0RB1LA_1LB1LC_1RD1RF_0LA0RE_0LD1RE_0RD0RF 1LA1LB_1RC1RF_0LE0RD_0LC1RD_0RA1LE_0RA0RF 1LA1LB_1RC1RF_0LE0RD_0LC1RD_0RA1LE_0RC0RF".split(): L.append(("P+1",1,0,s))
for s in "0RB0LE_0LC1RB_1RC1RD_1LA1LF_0RA1LE_0LA0LF 0RB0LE_0LC1RB_1RC1RD_1LA1LF_0RA1LE_0LC0LF 1RB1RF_0LD0RC_0LB1RC_0RE1LD_1LE1LA_0RB0RF 1RB1RF_0LD0RC_0LB1RC_0RE1LD_1LE1LA_0RE0RF".split(): L.append(("B+1",1,1,s))
for name,c,b,s in L:
    tab=parse(s); ev=set(); od=set()
    for v in range(4,120,2):
        S,_=seg(tab,v,c,b); ev|={(k[0],k[2]) for k in S}
    for v in range(3,120,2):
        S,_=seg(tab,v,c,b); od|={(k[0],k[2]) for k in S}
    f=lambda X: ' '.join(sorted(N[q]+str(x) for q,x in X))
    print(f"{name:4} {s}  even:{len(ev):2} oddonly:{len(od-ev)} [{f(od-ev)}]")
