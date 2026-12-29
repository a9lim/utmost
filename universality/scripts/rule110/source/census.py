"""Census of converters of the front's stream: the first model of satconv's
free-output encoding for each period P = n (32, -32) + a (3, 2), its output
classified (satrun.classify), in parallel.

python census.py W BUDGET WORKERS n1[:a0:a1:step] n2 ...
"""
import os
import sys
import time
from multiprocessing import Pool
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)


def one(args):
    N, A, W, budget = args[:4]
    touch, nonzero = (args[4], args[5]) if len(args) > 4 else (0, False)
    import satconv
    import satrun
    from pysat.solvers import Solver
    t0 = time.time()
    try:
        b, cvar, ovar, basis, info = satconv.build(N, A, W, 0, verbose=False, touch=touch, nonzero=nonzero)
    except AssertionError as e:
        return (N, A, 'skip', str(e), 0)
    T, X = info[0], info[1]
    s = Solver(name='cadical153', bootstrap_with=b.cl)
    s.conf_budget(budget)
    r = s.solve_limited()
    dt = round(time.time() - t0, 1)
    if r is None:
        return (N, A, 'unknown', '', dt)
    if not r:
        return (N, A, 'UNSAT', '', dt)
    model = set(l for l in s.get_model() if l > 0)
    outv = {k: (v in model) for k, v in ovar.items()}
    objs, arr, good = satrun.classify(outv, basis, T, X)
    win0 = ''.join('1' if cvar[0][o] in model else '0' for o in range(W + 1))
    return (N, A, 'SAT', '%s %s %s win %s' % (dict(objs), arr, 'GOOD' if good else '', win0), dt)


if __name__ == '__main__':
    W, budget, workers = (int(a) for a in sys.argv[1:4])
    touch = int(os.environ.get('TOUCH', '0'))
    nonzero = os.environ.get('NONZERO', '') == '1'
    jobs = []
    for spec in sys.argv[4:]:
        p = [int(z) for z in spec.split(':')]
        N = p[0]
        a0, a1, st_ = (p[1], p[2], p[3]) if len(p) > 1 else (0, 16 * N, 1)
        jobs += [(N, A, W, budget, touch, nonzero) for A in range(a0, a1 + 1, st_)]
    with Pool(workers) as pool:
        for res in pool.imap_unordered(one, jobs):
            print(*res, flush=True)
