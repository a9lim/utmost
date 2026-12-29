"""Evaluate a certificate's classes and level values on configurations."""
import sys
sys.path.insert(0, __import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)), '..'))
import numpy as np
from lplevels import Cert, mat

def classL(c, left):  # left nearest first; DFA reads from far end
    a = 0
    for x in reversed(left):
        a = c.dl[a * c.n + x]
    return a
def classR(c, right):
    b = 0
    for x in reversed(right):
        b = c.dr[b * c.n + x]
    return b
def vecL(c, L, left):
    d = L['d']; v = np.array(L['l0'], dtype=object)
    a = 0
    for x in reversed(left):
        v = v.dot(mat(L, 'al', a * c.n + x)); a = c.dl[a * c.n + x]
    return v
def vecR(c, L, right):
    d = L['d']; v = np.array(L['r0'], dtype=object)
    b = 0
    for x in reversed(right):
        v = mat(L, 'ar', b * c.n + x).dot(v); b = c.dr[b * c.n + x]
    return v
def config_lists(tape, pos):
    nz = [k for k in tape if tape[k]]
    lo = min(nz + [pos]); hi = max(nz + [pos])
    left = [tape.get(i, 0) for i in range(pos - 1, lo - 1, -1)]
    right = [tape.get(i, 0) for i in range(pos + 1, hi + 1)]
    return left, tape.get(pos, 0), right
def evaluate(c, q, tape, pos):
    left, s, right = config_lists(tape, pos)
    a, b = classL(c, left), classR(c, right)
    cl = c.cls(a, q, s, b)
    vals = []
    for L in c.levels:
        vals.append(int(vecL(c, L, left).dot(mat(L, 'w', cl)).dot(vecR(c, L, right))))
    return (a, q, s, b), c.nonhalt[cl], vals
