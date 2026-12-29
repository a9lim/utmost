"""Pair 1's event alone: the diffsweep tape with only K leaders, so that
after pair 1 at most a partial read of the tail happens.  Counts data and
chars no longer Ebars (consumed, or being read); prints cases where data
exceed chars consumed.

python3 fewK.py g c1 n0 n1 K1,K2,...
"""
import sys
import diffsweep

if __name__ == '__main__':
    g, c1, n0, n1 = map(int, sys.argv[1:5])
    Ks = [int(z) for z in sys.argv[5].split(',')]
    for n in range(n0, n1 + 1):
        row = []
        flag = ''
        for K in Ks:
            data, slow, nE, nchar = diffsweep.one(g, c1, n, K)
            used = nchar - nE
            row.append('K%d:%d/%d%s' % (K, data, used, '*' if slow else ''))
            if data > used:
                flag = '  <-- data > chars'
        print('c1=%d n=%3d  %s%s' % (c1, n, '  '.join(row), flag), flush=True)
