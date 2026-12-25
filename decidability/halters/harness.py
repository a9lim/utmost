import os
"""Verification harness for halting-set descriptions and rank functions.

Canonical configuration: (q, L, s, R)
  q  state index, s head symbol,
  L  tuple of cells left of the head, nearest first, far blanks stripped,
  R  tuple of cells right of the head, nearest first, far blanks stripped.
"""
import itertools, subprocess, sys, time
from tm import parse, MACHINES

HERE = os.path.dirname(os.path.abspath(__file__))

def push(w, T):
    if w == 0 and not T:
        return ()
    return (w,) + T

def step(Tm, cfg):
    """None if the configuration is on a halt transition, else the successor."""
    q, L, s, R = cfg
    a = Tm[(q, s)]
    if a is None:
        return None
    w, d, nq = a
    if d == 1:
        return (nq, push(w, L), R[0] if R else 0, R[1:])
    return (nq, L[1:], L[0] if L else 0, push(w, R))

def fmt(cfg):
    q, L, s, R = cfg
    return chr(65 + q) + ':' + ''.join(map(str, L[::-1])) + '[' + str(s) + ']' + ''.join(map(str, R))

def cfg_of(text):
    st, rest = text.split(':')
    i = rest.index('[')
    L = tuple(int(c) for c in rest[:i])[::-1]
    s = int(rest[i + 1])
    R = tuple(int(c) for c in rest[i + 3:])
    while L and L[-1] == 0: L = L[:-1]
    while R and R[-1] == 0: R = R[:-1]
    return (ord(st) - 65, L, s, R)

def configs(span, nstates=2, nsym=3):
    """Every start configuration of exact span `span` (hull of head and nonblank cells)."""
    for q in range(nstates):
        for h in range(span):
            for L in itertools.product(range(nsym), repeat=h):
                if h and L[-1] == 0:
                    continue
                for R in itertools.product(range(nsym), repeat=span - 1 - h):
                    if R and R[-1] == 0:
                        continue
                    for s in range(nsym):
                        yield (q, L, s, R)

def to_line(cfg, cap):
    q, L, s, R = cfg
    cells = ''.join(map(str, L[::-1])) + str(s) + ''.join(map(str, R))
    return f'{q} {len(L)} {cells} {cap}\n'

def brute(spec, cfgs, cap):
    """Halting step counts (or -1) for a list of configurations, via the C runner."""
    inp = ''.join(to_line(c, cap) for c in cfgs)
    out = subprocess.run([HERE + '/brute2', spec], input=inp, capture_output=True, text=True).stdout.split()
    return [int(x) for x in out]

def check_halting_set(name, pred, spans, cap_halt=10**9, cap_non=300000, nstates=2, nsym=3, verbose=True):
    """pred(cfg) -> True iff the description says cfg halts.
    For each span: every predicted halter must halt (cap_halt); no predicted
    non-halter may halt within cap_non; and the predicted non-halting set must
    be closed under one step and contain no configuration on a halt transition."""
    spec = MACHINES[name]
    Tm = parse(spec)
    ok = True
    for span in spans:
        t0 = time.time()
        H, N = [], []
        bad_closure = 0
        for c in configs(span, nstates, nsym):
            if pred(c):
                H.append(c)
            else:
                N.append(c)
                n = step(Tm, c)
                if n is None or pred(n):
                    bad_closure += 1
                    if bad_closure <= 5:
                        print('   closure violation:', fmt(c), '->', 'HALT' if n is None else fmt(n))
        rh = brute(spec, H, cap_halt)
        rn = brute(spec, N, cap_non)
        bad_h = [c for c, r in zip(H, rh) if r < 0]
        bad_n = [c for c, r in zip(N, rn) if r >= 0]
        mx = max(rh) if rh else 0
        if verbose:
            print(f'{name} span {span}: configs={len(H)+len(N)} pred_halt={len(H)} pred_non={len(N)} '
                  f'max_halt_steps={mx} halter_mismatch={len(bad_h)} nonhalter_mismatch={len(bad_n)} '
                  f'closure_violations={bad_closure}  ({time.time()-t0:.1f}s)')
        for c in bad_h[:5]:
            print('   predicted halt but no halt:', fmt(c))
        for c in bad_n[:5]:
            print('   predicted non-halt but halts:', fmt(c))
        ok = ok and not bad_h and not bad_n and not bad_closure
    return ok

def check_rank(name, rank, inN, spans, nstates=2, nsym=3, max_steps=10**7, extra=(), verbose=True):
    """rank(cfg) -> comparable (tuple/int), defined outside N'.  inN(cfg) -> membership in the attractor N'.
    From every configuration outside N' of the given spans (plus `extra`), follow the run until it
    halts or enters N'; every step between two configurations outside N' must strictly lower the rank.
    Also checks N' is closed and halt-free on everything visited."""
    Tm = parse(MACHINES[name])
    seen = set()
    nsteps = 0
    viol = 0
    maxrank = None
    ended_halt = ended_N = 0
    def follow(c0):
        nonlocal nsteps, viol, maxrank, ended_halt, ended_N
        c = c0
        if inN(c):
            n = step(Tm, c)
            if n is None or not inN(n):
                viol += 1
                if viol <= 10: print('   N not closed/halt-free at', fmt(c))
            return
        r = rank(c)
        k = 0
        while True:
            if c in seen:
                return
            seen.add(c)
            n = step(Tm, c)
            if n is None:
                ended_halt += 1
                return
            nsteps += 1
            if inN(n):
                ended_N += 1
                return
            rn = rank(n)
            if not (rn < r):
                viol += 1
                if viol <= 10:
                    print('   rank not lowered:', fmt(c), r, '->', fmt(n), rn)
            c, r = n, rn
            k += 1
            if k > max_steps:
                print('   run too long from', fmt(c0)); return
    for span in spans:
        t0 = time.time()
        for c in configs(span, nstates, nsym):
            follow(c)
        if verbose:
            print(f'{name} rank: span {span} done; distinct configs visited={len(seen)} steps checked={nsteps} '
                  f'violations={viol}  ({time.time()-t0:.1f}s)')
    for t in extra:
        follow(cfg_of(t) if isinstance(t, str) else t)
    if extra and verbose:
        print(f'{name} rank: extras done; distinct configs visited={len(seen)} steps checked={nsteps} violations={viol}')
    return viol == 0
