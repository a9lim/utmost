#!/usr/bin/env python3
"""Run classes from the tails' top runs: the search behind rows 768 to 772 of
../data/4x2-extent-pass.tsv (notes: ../targets/4x2-sweeps.md section 10).

runcert.py builds run classes (a block stripped from the top of the rest, then a window) from
the blocks of the walk family's failing A cycle. On the sides of ../data/4x2-tailsfree-pass.tsv
A passes, so there is no cycle to read them from; here they come from the top runs of sampled
tails instead (period up to 4, at least two periods, the NB commonest). Each block is tried with
K2 in 2, 3 and window weights 'win' and 'per', then the phase-free kinds with counts mod 1 and 2,
at K in 3, 4, 5, with the measure weighing the word first (vw) and the words of extent at most
min(K, 3) simulated (sim). Without vw the window weights only rank the walk, and nothing passed.

python3 tailruns.py FILE [PROCS] [NB] > out   every side of FILE (machine, side per line): a line
                                              'PASS' + an extent-pass row (8 columns) + the run
                                              class, cost, table size and seconds; or 'FAIL'
"""
import sys, signal, time
import runcert as RC
import extcert as E
from walkabs import table, mirror

LIMIT = 8


def tail_blocks(spec, side, Pmax=4, N=300):
    """the least-period blocks that start the sampled tails with two or more copies, most
    frequent first"""
    sp = mirror(spec) if side == 'R' else spec
    T, m = table(sp)
    lent = sorted({a[2] for a in T.values() if a and a[1] == 'L'})
    cnt = {}
    for u in E.sample_tails(T, lent, N=N, maxlen=40):
        for P in range(1, Pmax + 1):
            k = 0
            while k + P < len(u) and u[k + P] == u[k]: k += 1
            if k + P >= P + 2 and k + P >= 2 * P:
                b = tuple(u[:P])
                if RC.minper(b) == P: cnt[b] = cnt.get(b, 0) + 1
    return sorted(cnt, key=lambda b: (-cnt[b], b))


def candidates(spec, side, NB=4):
    bl = tail_blocks(spec, side)[:NB]
    for b in bl:
        for K2 in (2, 3):
            for kind in ('win', 'per'):
                yield b, K2, 1, kind
    for b in bl:
        for mod in (1, 2):
            for K2 in (2, 3):
                for kind in ('win-free', 'per-free'):
                    yield b, K2, mod, kind


def _alarm(*a): raise TimeoutError


def search(line, NB=4, Ks=(3, 4, 5), maxc=16):
    spec, side = line.split()[:2]
    sp = mirror(spec) if side == 'R' else spec
    signal.signal(signal.SIGALRM, _alarm)
    t0 = time.time(); seen = {}; n = 0
    for b, K2, mod, kind in candidates(spec, side, NB):
        n += 1
        if n > maxc: break
        dfa, wt = RC.run_class(b, K2, mod, kind)
        for K in Ks:
            sim = min(K, 3)
            signal.alarm(LIMIT)
            try: r, M = E.analyze(sp, K, dfa, None, strata=True, wt=wt, vw=True, sim=sim)
            except TimeoutError: r = 'timeout'
            finally: signal.alarm(0)
            if r == 'pass':
                row = [spec, side, str(K), repr(dfa).replace(' ', ''), 'all',
                       repr(wt).replace(' ', ''), 'vw', str(sim)]
                return 'PASS\t' + '\t'.join(row) + '\t%s/%d/%d/%s\t%d\t%d\t%.0f' % (
                    ''.join(map(str, b)), K2, mod, kind, M.cost, len(M.S), time.time() - t0)
            seen[r[:40]] = seen.get(r[:40], 0) + 1
    return 'FAIL\t%s\t%s\t%d\t%.0f\t%r' % (spec, side, n, time.time() - t0, seen)


def _one(args): return search(*args)


if __name__ == '__main__':
    import multiprocessing as mp
    lines = [l for l in open(sys.argv[1]) if l.strip() and not l.startswith(('#', 'machine'))]
    procs = int(sys.argv[2]) if len(sys.argv) > 2 else 8
    NB = int(sys.argv[3]) if len(sys.argv) > 3 else 4
    with mp.Pool(procs) as p:
        for r in p.imap_unordered(_one, [(l, NB) for l in lines], chunksize=1): print(r, flush=True)
