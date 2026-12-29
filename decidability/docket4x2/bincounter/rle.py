import sys,re
for line in sys.stdin:
    p=line.split()
    if len(p)<2 or ':' not in p[1]: print(line.strip()); continue
    t=p[0]; c=p[1]; q,s=c.split(':')
    s=s.replace('[','').replace(']','')
    out=[]
    for m in re.finditer(r'1+|0+',s):
        g=m.group()
        out.append('1'*len(g) if g[0]=='1' else (str(len(g)) if len(g)>0 else ''))
    print(t, q, ' '.join(out))
