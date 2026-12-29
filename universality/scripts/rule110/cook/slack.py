import sys; import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import cook, bench
B = cook.load_blocks()
aps, tape = ['YYYYYY', 'NNNNNN'], 'YN'
v0 = cook.v_of(aps)
def run(label, **kw):
    try:
        cfg = cook.compile_ct(aps, tape, blocks=B, **kw)
        r = bench.run_bench(None, None, 14, cfg=cfg, max_t=1500000)
        print(label, 'OK ' if r['ok'] else 'BAD', r['got'], 't=%d' % r['t'], flush=True)
    except AssertionError as e:
        print(label, 'assert', e, flush=True)
U = cook.left_unit
which = sys.argv[1]
if which == 'v':
    for d in [1, 2, 3, 5, -1, -5, -100, -400, -700]:
        run('v=%d' % (v0 + d), v=v0 + d)
elif which == 'mix':
    run('mix v0,2v0,v0+3', left_seq=U(v0) + U(2 * v0) + U(v0 + 3))
    run('mix v0+1,v0+250', left_seq=U(v0 + 1) + U(v0 + 250))
elif which == 'gaps':
    for g in [(14, 11, 12), (12, 11, 12), (13, 12, 12), (13, 10, 12), (13, 11, 13), (13, 11, 11),
              (14, 12, 13), (16, 14, 15), (10, 8, 9), (20, 20, 20), (5, 5, 5)]:
        run('gaps=%s' % (g,), gaps=g)
