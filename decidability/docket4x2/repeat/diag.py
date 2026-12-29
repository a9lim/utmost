"""Which table keys on tails leave non-tails, and are they called first or later in a cell process?"""
import sys, pickle, collections
import os; sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
import extcert as E
from walkabs import mirror
E.STEPS = 20000
spec, side, K = sys.argv[1], sys.argv[2], int(sys.argv[3])
d, dfa, R = pickle.load(open(sys.argv[4], 'rb'))[0]
calls = collections.defaultdict(set)   # key -> {'first', 'later'}
orig = E.Machine.procd
def procd(self, q, x, a, G, reader=None, memo=None, stack=None):
    t = self.T[(q, x)]
    if t is not None and t[1] == 'L':
        calls[(t[2], a)].add('later' if getattr(self, '_later', False) else 'first')
    return orig(self, q, x, a, G, reader, memo, stack)
# mark: a call is 'later' when the process reached it after a sub-visit returned
src_patch = None
M = E.Machine(mirror(spec) if side == 'R' else spec, K, dfa=dfa, R=R, strata=True, sim=K)
# instrument: wrap procd so recursion from an outcome sets _later
def procd2(self, q, x, a, G, reader=None, memo=None, stack=None, later=False):
    if memo is None: memo = {}; stack = set()
    st = (q, x, a, G)
    t = self.T[(q, x)]
    if t is not None and t[1] == 'L': calls[(t[2], a)].add('later' if later else 'first')
    if st in memo: return memo[st]
    if st in stack: raise E.Fail("cycle")
    stack.add(st); res = {}
    if t is None: res[None] = None
    else:
        w, dr, q2 = t
        if dr == 'R': res[(q2, self.cons(w, a), G)] = self.cut(w, a)
        else:
            k2 = (q2, a); outs = self.key(k2)
            if reader is not None: self.deps[k2].add(reader)
            for o in list(outs):
                if o is None: res[None] = None; continue
                d0 = self.D[(k2, o)]
                for oo, dd in procd2(self, o[0], w, o[1], self.gadd(G, o[2]), reader, memo, stack, True).items():
                    v = None if oo is None else E.dadd(d0, dd)
                    res[oo] = v if oo not in res else E.dmax(res[oo], v)
    stack.discard(st); memo[st] = res
    return res
E.Machine.procd = procd2
try:
    r = M.analyze()
except E.Fail as e:
    r = str(e)
print('result', r, 'keys', len(M.S))
bad = [(k, outs) for k, outs in M.S.items() if M.rtype(k[1]) and any(o is not None and not M.rtype(o[1]) for o in outs)]
print(len(bad), 'tail keys with non-tail outcomes')
for k, outs in bad[:12]:
    q, A = k
    nt = [o for o in outs if o is not None and not M.rtype(o[1])]
    print('ABCD'[q], A, sorted(calls.get(k, {'(top)'})), 'outs', len(outs), 'non-tail', len(nt), nt[:3])
# which keys first produce non-tails from tail inputs: those whose own sub-keys are all clean
dirty = {k for k, _ in bad}
sub = collections.defaultdict(set)
for k2, rd in M.deps.items():
    for k in rd: sub[k].add(k2)
roots = [k for k in dirty if all(k2 not in dirty and M.rtype(k2[1]) for k2 in sub[k])]
print(len(roots), 'root dirty keys (every sub-key a clean tail key)')
for k in roots[:6]:
    q, A = k
    print('ROOT', 'ABCD'[q], A, sorted(calls.get(k, {'(top)'})))
    for x, a0 in M.heads(A):
        t = M.T[(q, x)]
        print('   head', x, 'below', a0, 'trans', t)
        if t and t[1] == 'L':
            k2 = (t[2], a0)
            for o in sorted(M.S[k2], key=str):
                if o is None: continue
                w = t[0]; t2 = M.T[(o[0], w)]
                nxt = None
                if t2 and t2[1] == 'R': nxt = ('exit', 'ABCD'[t2[2]], M.cons(t2[0], o[1]), M.rtype(M.cons(t2[0], o[1])))
                elif t2: nxt = ('then', 'ABCD'[t2[2]], o[1], M.rtype(o[1]))
                print('      first', 'ABCD'[k2[0]], k2[1], '->', 'ABCD'[o[0]], o[1], 'g', o[2], '|', nxt)
nt_in = [k for k in dirty if any(not M.rtype(k2[1]) for k2 in sub[k])]
print(len(nt_in), 'dirty keys calling a sub-visit on a possible non-tail')
# order dirty keys by when they first got a non-tail outcome: rerun fixpoint tracing is costly; instead
# show, for a dirty key whose dirty sub-keys are all non-tail-input ones, the process
for k in nt_in[:3]:
    q, A = k
    print('KEY', 'ABCD'[q], A)
    for x, a0 in M.heads(A):
        t = M.T[(q, x)]
        if not (t and t[1] == 'L'): print('   head', x, t); continue
        k2 = (t[2], a0)
        print('   head', x, 'first', 'ABCD'[k2[0]], a0, 'tail?', M.rtype(a0))
        for o in sorted(M.S[k2], key=str)[:8]:
            if o is None: continue
            t2 = M.T[(o[0], t[0])]
            print('      ->', 'ABCD'[o[0]], o[1], 'tail?', M.rtype(o[1]), 'g', o[2], '| next', t2,
                  'on', o[1] if t2 and t2[1] == 'L' else M.cons(t2[0], o[1]) if t2 else None)
