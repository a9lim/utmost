"""Is the front's eater E3 a reusable gate for left-movers?

State-3 front, a C2 at 200 cells (it becomes E3, which recedes at -6/71 and
emits single As, k = 1, 160 cells apart), and a left-mover X placed d cells
further right.  X crosses (or is absorbed by) E3's output stream and then
meets E3.  Report, per placement: what the leftmost non-stream object is at
the end (E3's period (213, -18) or not), and the A-speed objects right of it.

python3 -I e3gate.py STATE X d0 d1 [T]
"""
import os, sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'left'))
from gadget import analyse

st = int(sys.argv[1]); X = sys.argv[2]
d0, d1 = int(sys.argv[3]), int(sys.argv[4])
T = int(sys.argv[5]) if len(sys.argv) > 5 else 12000
for d in range(d0, d1):
    res = analyse(st, [('C2', 200), (X, d)], T)
    per = res.get('period')
    print(d, res['status'], per, res.get('objects_in'),
          round(res.get('velocity', 0), 4) if per else '',
          res.get('output_span_cells', ''), flush=True)
