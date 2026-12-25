"""Checks for hand-derived halting sets of (4,2) machines.

Canonical configuration: (q, L, s, R)
  q  state index, s head symbol,
  L  tuple of cells left of the head, nearest first, far blanks stripped,
  R  tuple of cells right of the head, nearest first, far blanks stripped.
"""
import itertools
import os
import subprocess
import time

from tm import parse

HERE = os.path.dirname(os.path.abspath(__file__))


def push(w, T):
    return () if (w == 0 and not T) else (w,) + T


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
    while L and L[-1] == 0:
        L = L[:-1]
    while R and R[-1] == 0:
        R = R[:-1]
    return (ord(st) - 65, L, s, R)


def configs(span, nstates=4, nsym=2):
    """Every start configuration whose hull (head and non-blank cells) has exactly `span` cells."""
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


def brute(spec, cfgs, cap):
    """Halting step counts (or -1 at the cap) for a list of configurations, via ./brute."""
    lines = []
    for q, L, s, R in cfgs:
        lines.append('%d %d %s %d\n' % (q, len(L), ''.join(map(str, L[::-1])) + str(s) + ''.join(map(str, R)), cap))
    exe = os.path.join(HERE, 'brute')
    if not os.path.exists(exe):
        subprocess.run(['cc', '-O2', '-o', exe, os.path.join(HERE, 'brute.c')], check=True)
    out = subprocess.run([exe, spec], input=''.join(lines), capture_output=True, text=True).stdout.split()
    return [int(x) for x in out]


def check_halting_set(spec, pred, spans, cap_halt=10**8, cap_non=10**6, verbose=True):
    """pred(cfg) -> True iff the description says cfg halts.

    For each span: every predicted halter must halt within cap_halt; no
    predicted non-halter may halt within cap_non; and the predicted
    non-halting set must be closed under one step and contain no
    configuration on a halt transition (this is the part that makes
    non-halting rigorous, checked on every configuration of the span)."""
    Tm = parse(spec)
    ok = True
    for span in spans:
        t0 = time.time()
        Hs, Ns = [], []
        bad_closure = 0
        for c in configs(span):
            if pred(c):
                Hs.append(c)
            else:
                Ns.append(c)
                n = step(Tm, c)
                if n is None or pred(n):
                    bad_closure += 1
                    if bad_closure <= 5:
                        print('   closure violation:', fmt(c), '->', 'HALT' if n is None else fmt(n))
        rh = brute(spec, Hs, cap_halt)
        rn = brute(spec, Ns, cap_non)
        bad_h = [c for c, r in zip(Hs, rh) if r < 0]
        bad_n = [c for c, r in zip(Ns, rn) if r >= 0]
        if verbose:
            print('span %d: configs=%d pred_halt=%d pred_non=%d max_halt_steps=%d halter_mismatch=%d '
                  'nonhalter_mismatch=%d closure_violations=%d  (%.1fs)'
                  % (span, len(Hs) + len(Ns), len(Hs), len(Ns), max(rh) if rh else 0, len(bad_h), len(bad_n),
                     bad_closure, time.time() - t0))
        for c in bad_h[:5]:
            print('   predicted halt but no halt:', fmt(c))
        for c in bad_n[:5]:
            print('   predicted non-halt but halts:', fmt(c))
        ok = ok and not bad_h and not bad_n and not bad_closure
    return ok


def table(spec, span, cap):
    """{cfg: steps or -1} for every configuration of exactly this span."""
    cs = list(configs(span))
    return dict(zip(cs, brute(spec, cs, cap)))
