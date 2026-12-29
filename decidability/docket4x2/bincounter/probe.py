import sys
from lexcheck import frontier_tapes
def tapestr(ones, head, lo):
    return ''.join('1' if i in ones else '0' for i in range(lo, head))
def show(L, nv=4):
    o,r=frontier_tapes(L)
    for (t,ones,head,mn) in o[:nv]:
        print('   ', t, tapestr(ones,head,-3), 'min', mn)
    print('   ', r, len(o))
for L in sys.argv[1:]:
    print(L); show(L, 6)
