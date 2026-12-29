"""T21 over its hand closed set with window sides: how many are left."""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import cpipe
spec = '1LB---_0RC0LD_0RD1RC_1LA0LB'
closed = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'sets', sys.argv[3] if len(sys.argv) > 3 else 't21.ctr')
wl, wr = map(int, sys.argv[1:3])
sl, dl = cpipe.product([0, 0], wl)
sr, dr = cpipe.product([0, 0], wr)
c, out = cpipe.sweep(spec, closed, len(sl), dl, len(sr), dr, seconds=int(os.environ.get('SECS', '60')))
print('\n'.join(l for l in out.split('\n') if 'NO RANK' in l or 'left' in l or 'RANK' in l or 'side_states' in l))
