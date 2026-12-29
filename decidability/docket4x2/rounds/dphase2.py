# symbolic delta phases: rho = unknown cells 'x'. Ops read d[0..c+2]; if any read cell is 'x' -> stop 'reach'.
import sys
class Reach(Exception): pass
def op(d,j):
    c=0
    while True:
        if d[c]=='x': raise Reach()
        if d[c]==0: c+=1
        else: break
    if d[c+1]=='x' or d[c+2]=='x': raise Reach()
    a=d[c+1]; e=d[c+2]; tau=d[c+3:]
    if c%2==0: return [1]*c+[a,1-e]+tau, j+1, 'Z'
    if j%2==1: return None, j, 'H'
    return [1]*(j-2)+[0,0]+[1]*(c+1)+[a,1-e]+tau, 1, 'S'
def phases(d, j=1, maxph=20):
    out=[]; z=0
    try:
        while len(out)<maxph:
            d2,j2,k=op(d,j)
            if k=='Z': z+=1
            elif k=='H': out.append('H%d'%z); return out
            else: out.append(z); z=0
            d,j=d2,j2
    except Reach:
        out.append('r%d'%z)
    return out
if __name__=='__main__':
    for m in range(0,26):
        print('m=%2d'%m, '  '.join('n%d:%s'%(n,','.join(map(str,phases([1]*m+[0,0]+[1]*n+['x']*60)))) for n in range(1,7)))
