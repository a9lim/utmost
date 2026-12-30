# run-length display of L: compress runs of 1s as 1^n
def rl(L):
    out=[]; i=0
    while i<len(L):
        if L[i]==1:
            j=i
            while j<len(L) and L[j]==1: j+=1
            out.append('1^%d'%(j-i) if j-i>1 else '1'); i=j
        else:
            out.append('S' if L[i]>=10**6 else str(L[i])); i+=1
    return ' '.join(out)
