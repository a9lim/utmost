import sys
def dstep(dl,j):
    c=0
    while dl[c]==0: c+=1
    a=dl[c+1]; e=dl[c+2]; tau=dl[c+3:]
    if c%2==0:
        return [1]*c+[a,1-e]+tau, j+1, 'Z',c
    if j%2==1: return None,j,'H',c
    return [1]*(j-2)+[0,0]+[1]*(c+1)+[a,1-e]+tau, 1, 'S',c
def show(d): return ''.join(map(str,d)).rstrip('0')
if __name__=='__main__':
    d=[int(ch) for ch in sys.argv[1]]+[0]*200; j=int(sys.argv[2]) if len(sys.argv)>2 else 1
    while d is not None:
        d2,j2,k,c=dstep(d,j)
        print(k,c,j,show(d))
        d,j=d2,j2
