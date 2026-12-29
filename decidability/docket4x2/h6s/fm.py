"""Memoized fold model with leading-zero stripping; also call recording."""
import sys, itertools
sys.setrecursionlimit(1000000)

class Halt(Exception): pass
HALT = 'H'

def one1(q, s):
    if q is HALT: return HALT
    U, D = q
    if D is None: return (U, s)
    if s >= 2: return HALT
    return (U + (D,), None)

memo = {}
CALLS = None   # if a list, record (caller W, callee V)
stack = []

def F(W):
    W = tuple(W)
    k = 0
    while k < len(W) and W[k] == 0: k += 1
    S = W[k:]
    if S in memo:
        r = memo[S]
    else:
        stack.append(S)
        q = ((), None)
        for m in S:
            q = OPS[m](q)
            if q is HALT: break
        stack.pop()
        memo[S] = r = q
    if r is HALT: return HALT
    return ((0,) * k + r[0], r[1])

def call(V):
    if CALLS is not None and stack: CALLS.append((stack[-1], strip(V)))
    return F(V)

def strip(W):
    W = tuple(W); k = 0
    while k < len(W) and W[k] == 0: k += 1
    return W[k:]

def two(q):
    U, D = q
    if D is None: return (U + (0,), None)
    return one1(call(U + (D,)), 2)

def three(q):
    U, D = q
    if D is None: return one1(call(U + (0,)), 2)
    return one1(one1(call(U + (D,)), 1), 1)

def four(q):
    U, D = q
    if D is None: return one1(one1(call(U + (0,)), 1), 1)
    r = one1(call(U + (D,)), 1)
    if r is HALT: return HALT
    return two(r)

OPS = {0: two, 1: three, 2: four}

def tau(q):
    U, D = q
    return one1(F(U + (D or 0,)), 1)
