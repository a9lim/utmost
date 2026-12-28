import sys, itertools, random
sys.path.insert(0, '.')
from systems import Queue, HALT
def survives(name, runs, word, gens, cap=60000):
    Q = Queue(name, runs, word)
    for g in range(gens):
        if len(Q) > cap: return 'big'
        r = Q.run_pass()
        if r: return r
    return 'ok'
rng = random.Random(3)
progs = []
for P in (3,4,5,6):
    for _ in range(6):
        runs = [rng.choice((1,2,2,3)) for _ in range(P)]
        runs[rng.randrange(P)] = 0
        progs.append(runs)
for name in ('N0','N1','M0'):
    print(name)
    for runs in progs:
        row=[]
        for L in (6,9,12,14):
            cnt=0; big=0
            for w in itertools.product((0,1), repeat=L):
                r = survives(name, runs, list(w), 7)
                if r=='ok': cnt+=1
                elif r=='big': big+=1
            row.append((L,cnt,big))
        print('  ', runs, row)
