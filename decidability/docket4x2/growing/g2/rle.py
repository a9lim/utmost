import sys; sys.path.insert(0,'.')
from tm import *
def rle(s):
    out=[];i=0
    while i<len(s):
        j=i
        while j<len(s) and s[j]==s[i]: j+=1
        out.append(s[i]+('' if j-i==1 else '^%d'%(j-i))); i=j
    return ' '.join(out)
