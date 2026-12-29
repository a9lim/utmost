import sys, collections
sys.path.insert(0, '/Users/a9lim/Work/utmost/.claude/worktrees/agent-a4d713cca74ce0bad/decidability/docket4x2')
import extcert as E
from walkabs import table, mirror
def tails(spec, side, N=2000, maxlen=40):
    T, m = table(mirror(spec) if side == 'R' else spec)
    lent = sorted({a[2] for a in T.values() if a and a[1] == 'L'})
    return T, lent, E.sample_tails(T, lent, N, maxlen)
if __name__ == '__main__':
    spec, side = sys.argv[1], sys.argv[2]
    N = int(sys.argv[3]) if len(sys.argv) > 3 else 400
    T, lent, ts = tails(spec, side, N)
    print('lent', lent)
    c = collections.Counter(len(t) for t in ts)
    print(sorted(c.items()))
    for t in sorted(ts, key=lambda t: (len(t), t))[:int(sys.argv[4]) if len(sys.argv) > 4 else 80]:
        print(len(t), ''.join(map(str, reversed(t))))
