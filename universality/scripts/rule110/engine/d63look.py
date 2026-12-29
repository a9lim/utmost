"""Rows at each check time (end of an l block) for a W wall and a D hit."""
import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'wall'))
from lib import compose
from d63 import ca_step, star
def checks(row, R):
    rows = [row]
    for _ in range(R): rows.append(ca_step(rows[-1]))
    out = []
    blocks = ''
    for r in range(R):
        a = rows[r]
        if a.endswith('111'): blocks += '|'
        if a.endswith('011'):
            b = rows[r + 1]
            out.append((r, b[-12:]))
    return out, rows
for nm, items in [('W', [('ether', 0, 70), ('wall', 3, 30)]),
                  ('D1', [('ether', 0, 70), ('g', 'D1', 0, 0), ('wall', 3, 10)]),
                  ('A', [('ether', 0, 70), ('g', 'A', 0, 0), ('wall', 3, 10)])]:
    row = compose(items).lstrip('0')
    ch, rows = checks(row, 420)
    print(nm, 'star at', star(row, 419))
    print('   ', ' '.join(s for r, s in ch[20:]))
    # 3-suffix block string
    bl = ''
    for r in range(1, 420):
        if rows[r].endswith('111'):
            bl += ' '
        bl += {'111': '', '101': 's', '001': 'l', '011': ''}[rows[r][-3:]]
    print('    blocks', bl.replace(' ', ''))
