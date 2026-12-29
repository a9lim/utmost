"""Register Cook's H glider (period (92, -18)) in the swap lane's library
from Martinez, McIntosh, Seck-Tuoh-Mora and Chapa-Vergara, "Determining a
regular language by glider-based structures called phases fi_1 in Rule 110"
(arXiv:0706.3348), App. A.15: H(A, f1_1) between copies of their ether
e = 11111000100110.

import hreg  -> st.LIB['H'] exists.   python3 -I hreg.py  -> self-check.
"""
import os
import sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'swap'))
import st                                       # noqa: E402

EM = '11111000100110'
H_A_F1 = '11111000101100000000111110001001101001111111000100110'

if 'H' not in st.LIB:
    st.row_register('H', EM * 12 + H_A_F1 + EM * 12, 'H')

if __name__ == '__main__':
    H = st.LIB['H']
    print(H, 'core', len(H.core), H.core)
    # independent check: the word is (92, -18)-periodic and not of a
    # smaller period along the same line
    s = EM * 20 + H_A_F1 + EM * 20
    print('periodic (92,-18):', st.periodic(s, 92, -18))
    for p, d in [(46, -9), (23, -9 / 2)]:
        if isinstance(d, int):
            print('periodic (%d,%d):' % (p, d), st.periodic(s, p, d))
    widths = sorted({len(c) for c, al, a in H.phase})
    print('core widths over the 92 phases:', widths[0], '..', widths[-1])

# B-hat (Martinez et al. App. A.5), period (12, -6)
BHAT_A_F1 = '111110001011011110011001111111000100110'
if 'Bhat' not in st.LIB:
    st.row_register('Bhat', EM * 12 + BHAT_A_F1 + EM * 12, 'Bbar')
