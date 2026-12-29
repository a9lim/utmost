"""Extent (extcert) with the tail DFA times a far-end window of j cells"""
import sys, os, signal
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
import extcert as E
from walkabs import mirror
from surv import D as DF
def product(dfa, R, j):
    # states: (t, win, frozen) ; win a string of cells read from the far end (deepest first)
    st = {(0, '', False): 0}; rows = []; todo = [(0, '', False)]
    while todo:
        s = todo.pop(0); t, win, fr = s
        row = []
        for x in (0, 1):
            t2 = dfa[t][x]
            if t2 == 0 and t == 0 and win == '': s2 = (0, '', False)
            elif fr: s2 = (t2, win, True)
            elif len(win) < j: s2 = (t2, win + str(x), False)
            else: s2 = (t2, win, True)
            if s2 not in st: st[s2] = len(st); todo.append(s2)
            row.append(st[s2])
        rows.append(tuple(row))
    inv = {v: k for k, v in st.items()}
    R2 = [i for i in range(len(rows)) if inv[i][0] in R]
    return tuple(rows), R2
spec, side = sys.argv[1], sys.argv[2]
dfa, R = DF[(spec, side)]
for j in map(int, sys.argv[3].split(',')):
    d2, R2 = product(dfa, set(R), j)
    for K in map(int, sys.argv[4].split(',')):
        for cap in (4,):
            def alarm(*a): raise TimeoutError
            signal.signal(signal.SIGALRM, alarm); signal.alarm(int(os.environ.get('TL', '120')))
            try:
                M = E.Machine(mirror(spec) if side == 'R' else spec, K, dfa=d2, R=frozenset(R2), strata=True, sim=K, cap=cap)
                M.analyze(); v = 'PASS keys %d' % len(M.S)
            except E.Fail as e: v = str(e)[:70]
            except TimeoutError: v = 'timeout'
            signal.alarm(0)
            print(spec, side, 'j', j, 'classes', len(d2), 'K', K, v, flush=True)
