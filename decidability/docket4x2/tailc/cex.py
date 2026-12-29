import subprocess, os, pickle, sys
sys.path.insert(0, '/Users/a9lim/Work/utmost/.claude/worktrees/agent-a4d713cca74ce0bad/decidability/docket4x2')
from walkabs import mirror
HERE = os.path.dirname(os.path.abspath(__file__))
def exact_c(spec, side, L, steps=100000):
    fn = os.path.join(HERE, 'ex_%s_%s_%d.pkl' % (spec, side, L))
    if os.path.exists(fn): return pickle.load(open(fn, 'rb'))
    sp = mirror(spec) if side == 'R' else spec
    out = os.path.join(HERE, 'c', 'w_%s_%s_%d.txt' % (spec, side, L))
    subprocess.run([os.path.join(HERE, 'c', 'closure'), sp, str(L), str(steps), out], check=True, capture_output=True)
    S = set()
    for line in open(out):
        w = int(line, 16); t = []
        while w: t.append(w & 1); w >>= 1
        S.add(tuple(t))
    pickle.dump(S, open(fn, 'wb'))
    return S
if __name__ == '__main__':
    import collections, time
    L = int(sys.argv[2])
    for line in open(sys.argv[1]):
        spec, side = line.split()
        t0 = time.time()
        S = exact_c(spec, side, L)
        c = collections.Counter(len(t) for t in S)
        print(spec, side, '%.0fs' % (time.time() - t0), ' '.join(str(c[i]) for i in range(L + 1)), flush=True)
