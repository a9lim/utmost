import sys, random
sys.path.insert(0, '.')
from systems import Queue, HALT
rng = random.Random(1)
for name in ('N0','N1','M0','M1'):
  for zfrac in (0.1, 0.25, 0.4):
    tally = {'halt':0,'long':0,'empty':0, 'big':0}
    gens_survived=[]
    for trial in range(400):
        P = rng.randint(3, 16)
        runs = [0 if rng.random()<zfrac else rng.choice((1,1,2,2,3)) for _ in range(P)]
        if 0 not in runs: runs[rng.randrange(P)] = 0
        word = [rng.randint(0,1) for _ in range(rng.randint(4,20))]
        Q = Queue(name, runs, word)
        res = None
        for g in range(40):
            if len(Q) > 200000: res='big'; break
            r = Q.run_pass()
            if r: res = 'halt' if r==HALT else 'empty'; break
        else: res='long'
        tally[res]+=1
        gens_survived.append(g)
    print(name, zfrac, tally)
