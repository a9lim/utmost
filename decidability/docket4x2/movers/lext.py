import random, itertools
from sim import parse
M='---1LB_1RC0LD_1LD0RB_0LA0LC'; tm=parse(M)
from collections import Counter
ext=Counter(); lastgap=Counter(); rext=Counter()
for L in range(1,13):
  for bits in itertools.product((0,1),repeat=L):
    for h in range(L):
      for q in range(4):
        tape={i:b for i,b in enumerate(bits)}; hh=h; qq=q
        lo=min([i for i in tape if tape[i]]+[hh]); hi=max([i for i in tape if tape[i]]+[hh])
        events=[]; t=0
        while True:
            x=tape.get(hh,0); tr=tm[qq,x]
            if tr is None: break
            w,d,q2=tr
            if w and hh<lo: events.append(('L',t,'ABCD'[qq])); lo=hh
            if w and hh>hi: hi=hh
            tape[hh]=w; hh+=d; qq=q2; t+=1
        ext[len(events)]+=1
        for e in events: lastgap[(e[2],min(t-e[1],9))]+=1
print('left extensions per run:',sorted(ext.items()))
print('(state, steps from extension to halt):',sorted(lastgap.items()))
