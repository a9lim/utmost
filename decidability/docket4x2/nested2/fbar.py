"""The reduced recursion Fbar on lists with no trailing 1 or 5, and the measure
nu(Q) = (s(Q), Q[0]) of the consult's proof: every call made while evaluating Fbar(Q) is on a
list of smaller nu.  Checked here by asserting it at each call (the proof's postconditions IH(Q)
are checked too)."""
import sys, itertools, random
sys.setrecursionlimit(100000)
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from bigstep import F, trim1

def trim15(D):
    D = list(D)
    while D and D[-1] in (1, 5): D.pop()
    return tuple(D)

def s(Q):
    if not Q: return -1
    b = next(x for x in Q if x not in (1, 5))
    k = len(Q)
    return 3 * k - 2 if b % 4 == 2 else 3 * k - 1 if b % 4 == 0 else 3 * k

def nu(Q): return (s(Q), Q[0] if Q else 0)

calls = 0; fails = []
def Fb(Q):
    global calls
    calls += 1
    if not Q: return 0, ()
    a, P = Q[0], Q[1:]
    def call(R):
        if not nu(R) < nu(Q): fails.append(('nu', Q, R))
        return Fb(R)
    m, P1 = call(P)
    r, g, D = a, 1 + 3 * m, P1
    while True:
        if r == 1: out = (0, trim15((g,) + D)); break
        m, D1 = call(trim15((g,) + D))
        if r == 2: out = (1 + m, D1); break
        r, g, D = r - 2, 2 + 3 * m, D1
    # IH(Q) postconditions
    k, S = len(Q), s(Q); m, Q1 = out
    if a % 2:
        if not (m == 0 and s(Q1) <= S - 2): fails.append(('odd', Q, out))
    else:
        if not (m >= 1 and s(Q1) <= 3 * k - 4): fails.append(('even', Q, out))
        if (m >= 3 or (a % 4 == 2 and m >= 2)) and not s(Q1) <= 3 * k - 7: fails.append(('even+', Q, out))
    return out

def agrees(Q, T):
    """Lemma 4: F(Q ++ T) = (m, Q' ++ T') with T' in {1,5}*"""
    m, Q1 = Fb(Q)
    m2, D2 = F(Q + T)
    return m2 == m and D2[:len(Q1)] == Q1 and all(x in (1, 5) for x in D2[len(Q1):])

if __name__ == '__main__':
    n = 0
    for k in range(1, 6):
        for Q in itertools.product(range(1, 10), repeat=k):
            if Q[-1] in (1, 5): continue
            Fb(Q); n += 1
    print('exhaustive k<=5, entries<=9:', n, 'lists', calls, 'calls', len(fails), 'fails', fails[:3])
    rnd = random.Random(7); n = 0
    for t in range(20000):
        k = rnd.randint(1, 12)
        Q = tuple(rnd.choice([1, 1, 2, 2, 3, 4, 4, 5, 5, 6, 7, 8, 9, 10, 12, 13, 17, 21]) for _ in range(k))
        Q = trim15(Q)
        if not Q: continue
        Fb(Q); n += 1
    print('random k<=12:', n, 'lists', calls, 'calls', len(fails), 'fails', fails[:3])
    rnd = random.Random(8); bad = 0
    for t in range(3000):
        Q = trim15(tuple(rnd.choice([1, 2, 3, 4, 5, 6]) for _ in range(rnd.randint(0, 4))))
        T = tuple(rnd.choice([1, 5]) for _ in range(rnd.randint(0, 4)))
        if not agrees(Q, T): bad += 1
    print('Lemma 4 (F on Q ++ T vs Fbar on Q):', bad, 'bad of 3000')
