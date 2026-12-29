"""Real call graph of a side, by memoized recursion on the cell process.

Visits go left (the R side is mirrored). A word is a tuple, near end first, trailing blanks
trimmed. visit(q, w) is
  ('H',)            halts
  ('E',)            escapes (goes left for ever over blanks)
  ('?',)            does not resolve within the limits (a call cycle, or too many sub-visits)
  ('R', r, w')      comes back in r leaving w'
The visit on a nonblank word x::v is the cell process of x with sub-visits on v (memoized);
the visit on the blank word is simulated directly (it may be a translated cycler).

Edges: (q, w) -> (q2, u, i) for the i-th sub-visit of the cell process of (q, w), on the word u
below at that moment.

Tail languages come from ../catd/dfas.tsv (reverse DFA from the far end, tail classes) or are
'all'.
"""
import os, sys, ast, functools
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..'))
from walkabs import table, mirror, left_forever
sys.setrecursionlimit(100000)
S = 'ABCDEFGH'


def load_dfa(spec, side):
    for line in open(os.path.join(HERE, '..', 'catd', 'dfas.tsv')):
        f = line.rstrip('\n').split('\t')
        if f[0] == spec and f[1] == side:
            rows, tl = ast.literal_eval(f[4])
            return [list(r) for r in rows], set(tl)
    return None


class Side:
    def __init__(self, spec, side, maxsub=64, bsteps=20000, maxlen=48):
        self.spec, self.side = spec, side
        sp = mirror(spec) if side == 'R' else spec
        T, m = table(sp)
        self.m = m
        self.T = T
        self.lent = sorted({a[2] for a in T.values() if a and a[1] == 'L'})
        self.lf = [left_forever(T, q) for q in range(m)]
        self.memo = {}
        self.busy = set()
        self.maxsub = maxsub
        self.bsteps = bsteps
        self.maxlen = maxlen
        self.calls = 0
        self.maxcalls = 3000000
        self.edges = {}   # (q, w) -> list of (q2, u)
        d = load_dfa(spec, side)
        self.dfa = d

    def blank(self, q):
        """visit from q on the blank word, simulated"""
        T = self.T
        tape = {}
        pos = 0
        hi = 0   # one past the deepest nonblank
        for _ in range(self.bsteps):
            if pos >= hi and self.lf[q]:
                return ('E',)
            a = T[(q, tape.get(pos, 0))]
            if a is None:
                return ('H',)
            tape[pos] = a[0]
            if a[0] and pos >= hi:
                hi = pos + 1
            pos += 1 if a[1] == 'L' else -1
            q = a[2]
            if pos < 0:
                w = [tape.get(i, 0) for i in range(hi)]
                while w and w[-1] == 0:
                    w.pop()
                return ('R', q, tuple(w))
        return ('?',)

    def visit(self, q, w):
        key = (q, w)
        if key in self.memo:
            return self.memo[key]
        if not w:
            r = self.blank(q)
            self.memo[key] = r
            return r
        if key in self.busy or len(w) > self.maxlen or self.calls > self.maxcalls:
            return ('?',)
        self.calls += 1
        self.busy.add(key)
        T = self.T
        c = w[0]
        u = w[1:]
        st = q
        ed = []
        res = None
        for _ in range(self.maxsub):
            a = T[(st, c)]
            if a is None:
                res = ('H',)
                break
            c = a[0]
            if a[1] == 'R':
                ww = (c,) + u
                if not any(ww):
                    ww = ()
                res = ('R', a[2], ww)
                break
            ed.append((a[2], u))
            s = self.visit(a[2], u)
            if s[0] != 'R':
                res = s
                break
            st, u = s[1], s[2]
        else:
            res = ('?',)
        self.busy.discard(key)
        self.memo[key] = res
        self.edges[key] = ed
        return res

    def cls(self, w):
        """class of w in the side's tail DFA (reading from the far end)"""
        rows, tl = self.dfa
        l = 0
        for x in reversed(w):
            l = rows[l][x]
        return l

    def is_tail(self, w):
        if self.dfa is None:
            return True
        rows, tl = self.dfa
        l = 0
        if 0 not in tl:
            tl = tl | {0}
        for x in reversed(w):
            l = rows[l][x]
            if l not in tl:
                return False
        return True

    def tails(self, n):
        """every tail of extent at most n"""
        out = [()]
        if self.dfa is None:
            rows, tl = [[0, 1], [1, 1]], {0, 1}
        else:
            rows, tl = self.dfa
        tl = set(tl) | {0}

        def rec(suf, l):
            if len(suf) == n:
                return
            for x in (0, 1):
                if not suf and x == 0:
                    continue
                l2 = rows[l][x]
                if l2 in tl:
                    s2 = (x,) + suf
                    out.append(s2)
                    rec(s2, l2)
        rec((), 0)
        return out


def val(w, base=2):
    v = 0
    for x in reversed(w):
        v = v * base + x
    return v


def wstr(w):
    """far end first, as the notes write words"""
    return ''.join(map(str, reversed(w))) or '-'


if __name__ == '__main__':
    spec, side, N = sys.argv[1], sys.argv[2], int(sys.argv[3])
    sd = Side(spec, side)
    tl = sd.tails(N)
    res = {}
    for q in sd.lent:
        for w in tl:
            r = sd.visit(q, w)
            res[r[0]] = res.get(r[0], 0) + 1
    print(spec, side, 'tails', len(tl), 'outcomes', res, 'memo', len(sd.memo))
