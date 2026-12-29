"""Driver for satwall: boundaries, time limits, a log of every instance.

  python drive.py ether  T K[,K..] [p3] [clock] [--tau a:b] [--limit s] [--jobs n]
  python drive.py ebar2  T K[,K..] [p3] [--streams all|i,j] [--limit s] [--jobs n]

ether: the left boundary is plain ether (columns of the ether at the
       boundary cells, rotated in time by tau); with `clock`, solutions
       that are 7-periodic in time (ether, parked C's, the plain wall W)
       are excluded, so a model is a wall oscillator of a new period.
ebar2: the left boundary is a stream of two Ebars per period T (every
       valid placement of the second Ebar, stream2.EStream).
Results are appended to engine_log.tsv; models to models/*.txt.
"""
import sys, os, time, json, threading
from multiprocessing import Pool
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from satwall import Inst, show            # noqa: E402
from pysat.solvers import Solver          # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))
LOG = os.path.join(HERE, 'engine_log.tsv')
ETHER = [0, 0, 0, 1, 0, 0, 1, 1, 0, 1, 1, 1, 1, 1]   # e(x, t) = ETHER[(x + 4t) % 14]


def ether_col(x, T, tau=0):
    return [ETHER[(x + 4 * (t + tau)) % 14] for t in range(T)]


def solve_limited(inst, limit, extra=()):
    if inst.unsat:
        return 'UNSAT', None
    s = Solver(name='cadical195', bootstrap_with=inst.clauses + list(extra))
    timer = threading.Timer(limit, s.interrupt) if limit else None
    if timer:
        timer.start()
    r = s.solve_limited(expect_interrupt=True)
    if timer:
        timer.cancel()
    if r is None:
        s.delete()
        return 'TIMEOUT', None
    if not r:
        s.delete()
        return 'UNSAT', None
    model = set(l for l in s.get_model() if l > 0)
    s.delete()
    return 'SAT', inst.decode(model)


def not7(inst):
    """Clauses (with fresh vars) saying the free region is not 7-periodic."""
    T, K = inst.T, inst.K
    top = K * T + 1
    cls, ds = [], []
    for x in range(-K, 0):
        for t in range(T):
            a, b = inst.var(x, t), inst.var(x, t + 7)
            if isinstance(a, bool) or isinstance(b, bool):
                continue
            d = top; top += 1
            ds.append(d)
            # d -> a != b
            cls += [[-d, a, b], [-d, -a, -b]]
    cls.append(ds)
    return cls


def job(args):
    kind, T, K, p3, clock, param, limit = args
    t0 = time.time()
    if kind == 'ether':
        tau = param
        c0, c1 = ether_col(-K - 2, T, tau), ether_col(-K - 1, T, tau)
        tag = f'tau={tau}'
    else:
        from stream2 import EStream
        tau1, s1, rot = param
        st = EStream([('Ebar', 0, 0), ('Ebar', tau1, s1)], T)
        cols = st.columns([-1, 0])
        c0 = cols[-1][rot:] + cols[-1][:rot]
        c1 = cols[0][rot:] + cols[0][:rot]
        tag = f'stream=({tau1},{s1}) rot={rot}'
    inst = Inst(T, K, c0, c1, p3=p3).build()
    extra = not7(inst) if clock else ()
    res, g = solve_limited(inst, limit, extra)
    dt = time.time() - t0
    line = f"{kind}\tT={T}\tK={K}\tp3={int(p3)}\tclock={int(clock)}\t{tag}\t{res}\t{dt:.1f}s"
    if g:
        os.makedirs(os.path.join(HERE, 'models'), exist_ok=True)
        fn = os.path.join(HERE, 'models', f"{kind}_T{T}_K{K}_p3{int(p3)}_c{int(clock)}_{tag.replace(' ', '_').replace('=', '').replace(',', '_').replace('(', '').replace(')', '')}.txt")
        with open(fn, 'w') as f:
            f.write(line + '\n')
            f.write(json.dumps({str(k): v for k, v in g.items()}) + '\n')
            f.write(show(g, T) + '\n')
    with open(LOG, 'a') as f:
        f.write(line + '\n')
    return line


def main():
    a = sys.argv[1:]
    kind, T = a[0], int(a[1])
    Ks = [int(k) for k in a[2].split(',')]
    p3 = 'p3' in a
    clock = 'clock' in a
    limit = float(a[a.index('--limit') + 1]) if '--limit' in a else 600
    jobs = int(a[a.index('--jobs') + 1]) if '--jobs' in a else 4
    tasks = []
    if kind == 'ether':
        if '--tau' in a:
            lo, hi = map(int, a[a.index('--tau') + 1].split(':'))
        else:
            lo, hi = 0, (21 if p3 else 7)
        for K in Ks:
            for tau in range(lo, hi):
                tasks.append((kind, T, K, p3, clock, tau, limit))
    else:
        from stream2 import EStream
        good = []
        for tau1 in range(30):
            for s1 in range(0, 8 * T // 30 + 20):
                st = EStream([('Ebar', 0, 0), ('Ebar', tau1, s1)], T)
                if st.ok and st.periodic:
                    good.append((tau1, s1))
        if '--streams' in a and a[a.index('--streams') + 1] != 'all':
            idx = [int(i) for i in a[a.index('--streams') + 1].split(',')]
            good = [good[i] for i in idx]
        rots = range(3) if p3 else [0]
        for K in Ks:
            for g in good:
                for rot in rots:
                    tasks.append((kind, T, K, p3, clock, (g[0], g[1], rot), limit))
    print(f'{len(tasks)} instances', flush=True)
    with Pool(jobs) as pool:
        for line in pool.imap_unordered(job, tasks):
            print(line, flush=True)


if __name__ == '__main__':
    main()
