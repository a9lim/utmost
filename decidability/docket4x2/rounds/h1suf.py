import sys
from h1ev import events
w=sys.argv[1]
t,out=events(w,0,0)
for (tt,e,s,h) in out:
    if e!='L': continue
    k=0
    while k<min(len(s),len(w)) and s[-1-k]==w[-1-k]: k+=1
    print('%6d len=%3d untouched=%3d  %s | %s'%(tt,len(s),k,s[:len(s)-k],s[len(s)-k:]))
