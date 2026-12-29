import sys, random
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from enc import estep

def phi(e):
    n = len(e); R = 0; tot = 0
    for j in range(n - 1, -1, -1):
        if j % 2 == 0 and e[j] >= 2:
            tot += (2 ** (e[j] // 2) - 1) * 2 ** R
        R += e[j] // 2
    return tot

def kind(e):
    n = len(e); p = None
    for j in range(n - 1, -1, -2):
        if e[j] >= 2: p = j; break
    if p is None: return None
    if e[p] == 2:
        if p == 0: return 'mergeL'
        return 'mergeOdd' if e[p - 1] % 2 else 'mergeEven'
    return 'normal'

if __name__ == '__main__':
    rnd = random.Random(2)
    from collections import Counter
    c = Counter()
    for t in range(400):
        k = rnd.randint(1, 5)
        e = [rnd.randint(1, 7)]
        for j in range(k - 1): e += [rnd.randint(1, 6), rnd.randint(1, 7)]
        for s in range(400):
            f = estep(e)
            if isinstance(f, str): break
            d = phi(f) - phi(e)
            c[(kind(e), 'exact' if d == -1 else ('down' if d < 0 else 'UP'))] += 1
            e = f
    for k, v in sorted(c.items(), key=str): print(k, v)
