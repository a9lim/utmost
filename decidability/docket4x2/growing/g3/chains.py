import sys, random
from vis import *
from dk import prefix
random.seed(int(sys.argv[1])); best=[]
for t in range(int(sys.argv[2])):
    rs=[2]+[random.choice([1,2,2,3,4,5,6,0,1,2]) for _ in range(int(sys.argv[3]))]
    while rs[-1]==0: rs.pop()
    c=chain(word(rs))
    if len(c)>len(best): best=c
for x in best:
    if isinstance(x,list): k=prefix(x); print('6^%d'%k, x[1+k:])
    else: print(x)
