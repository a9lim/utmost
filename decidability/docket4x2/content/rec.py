"""The visit recursion of a side, read off the table (visits go left; R sides mirrored)."""
import sys, os
sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'..'))
from walkabs import mirror
S='ABCD'
for line in open(sys.argv[1]):
    spec, side = line.split()[:2]
    sp = mirror(spec) if side=='R' else spec
    rows=sp.split('_')
    print('==', spec, side, '(as left visits: %s)'%sp)
    rets=set(); lent=set()
    for q,row in enumerate(rows):
        for x in range(2):
            a=row[3*x:3*x+3]
            if a[0]=='-' : print('  %s(%d w) = halt'%(S[q],x)); continue
            w,d,q2=int(a[0]),a[1],a[2]
            if d=='R':
                print('  %s(%d w) = (%s, %d w)'%(S[q],x,q2,w)); rets.add((q2,w))
            else:
                lent.add(q2)
                print('  %s(%d w) = %s(%d w\') after (r, w\') = %s(w)   [r continues on the cell holding %d]'%(S[q],x,'r',w,q2,w))
    print('  right-move returns (state, top cell):', sorted(rets), ' left-entered:', ''.join(sorted(lent)))
