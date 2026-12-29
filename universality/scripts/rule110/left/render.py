"""Render one of the six front states in the lab frame.
python render.py STATE X0 NROWS VX VT [WIDTH]
Rows t = 0..NROWS-1; window starts at lab x = X0 + VX*t//VT, the front
being at x = -t (front time 0 at x = 0)."""
import sys
from attractors import walk
k=int(sys.argv[1]); X0=int(sys.argv[2]); n=int(sys.argv[3]); vx=int(sys.argv[4]); vt=int(sys.argv[5])
Wd=int(sys.argv[6]) if len(sys.argv)>6 else 110
S,log=walk(X0+n+Wd+200,64)[k]
for t in range(n):
    lo=X0+(vx*t)//vt
    s=''
    for x in range(lo,lo+Wd):
        o=x+t
        s+=('#' if S[o+1][t%len(S[o+1])] else '.') if 0<=o<len(S)-1 else ' '
    print('%4d %5d '%(t,lo)+s)
