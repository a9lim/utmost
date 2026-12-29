"""Try SAT engines for one stream and a range of widths K."""
import sys, time
from stream2 import EStream
from satwall import Inst, show

def stream_cols(base, T):
    st = EStream(base, T)
    assert st.ok and st.periodic, base
    cols = st.columns([-1, 0])
    return st, cols[-1], cols[0]

if __name__ == '__main__':
    T = int(sys.argv[1]); tau1 = int(sys.argv[2]); s1 = int(sys.argv[3])
    Ks = [int(k) for k in sys.argv[4].split(',')]
    p3 = len(sys.argv) > 5 and sys.argv[5] == 'p3'
    st, c0, c1 = stream_cols([('Ebar', 0, 0), ('Ebar', tau1, s1)], T)
    for K in Ks:
        t0 = time.time()
        inst = Inst(T, K, c0, c1, p3=p3).build()
        g = inst.solve()
        print(f"T={T} stream=({tau1},{s1}) K={K} p3={p3}: {'SAT' if g else 'UNSAT'} "
              f"vars={K*T} clauses={len(inst.clauses)} {time.time()-t0:.1f}s", flush=True)
        if g:
            print(show(g, T, rows=60))
            break
