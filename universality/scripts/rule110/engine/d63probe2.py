import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'wall'))
from lib import compose, SPEC
from d63fast import first_E, step, E_at
def timeline(row, T):
    """block string with time marks; E marked as '!'"""
    x = int(row, 2); out = []; lastb = 0
    for t in range(T):
        y = step(x)
        if E_at(x, y): out.append('!')
        e = y & 7
        if e == 5: out.append('s')
        elif e == 1: out.append('l')
        x = y
    return ''.join(out)
row = compose([('ether', 0, 70), ('g', 'D1', 0, 0), ('wall', 11, 22)]).lstrip('0')
tl = timeline(row, 420); print('D1 0 12 cut 11 :', tl[60:])
row = compose([('ether', 0, 70), ('g', 'D1', 0, 0), ('wall', 3, 22)]).lstrip('0')
tl = timeline(row, 420); print('D1 0 12 cut 3  :', tl[60:])
row = compose([('ether', 0, 70), ('wall', 3, 30)]).lstrip('0')
tl = timeline(row, 2640); print('bare cut 3     :', tl[-120:])
# what does the left front send? look at the row right half at t = 2000 vs ether
x = int(row, 2)
for t in range(2560): x = step(x)
s = bin(x)[2:]
print('row at 2560, last 200 cells:', s[-200:])
