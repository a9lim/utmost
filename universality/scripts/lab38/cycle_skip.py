"""One whole cycle of the T9 table except the supply of the bubble.

23 entries on eight symbols (0 1 x p d q y u); D/p and D/d are unused.
Start: a test wall W, the bubble u, the body at rest (1/q), history units,
a number to skip, y, a number n to read, y, later data.  A is on the first
body cell.  The walk carries the bubble to the skipped number's y, the count
reads n (one too high: the old y counts as a unit), and B copies every cell
left of the (n+1)-th marker; the run stops when B reaches W.

Checked: the printed cells follow the parity rule of toggle_core.py for
address n+1; the body is back (one cell left, markers q); everything between
the body and the data that is left is units.
"""
import random
T = {
 'A': {'1':'xLA','0':'xLA','x':'0RA','d':'pLA','p':'dRA','y':'1LB','q':'xLD','u':'1RD'},
 'B': {'1':'0RB','0':'1LB','p':'dRD','q':'dRD','d':'qLB','y':'xRB','x':'yLB','u':'1RA'},
 'D': {'1':'0RD','0':'yLB','q':'dRB','y':'xRD','u':'pRD','x':'uRA'},
}
def expect(prog, n):
    cells = prog[::-1]; out = []; m = 0; cut = None
    for i, c in enumerate(cells):
        if c == 'q': m += 1
        if cut is None:
            if c == 'q' and m == n: cut = i
            continue
        out.append('y' if m % 2 else '1')
    return None if cut is None else ''.join(out)
random.seed(3); ok = 0
for t in range(3000):
    body = ''.join(random.choice('1q') for _ in range(random.randint(2, 14)))
    nb = body.count('q')
    if nb < 1: continue
    n = random.randint(0, nb - 1)
    hist, skip = random.randint(0, 3), random.randint(0, 4)
    later = ''.join(random.choice('11y') for _ in range(random.randint(0, 6)))
    tape = list('Wu' + body + '1'*hist + '1'*skip + 'y' + '1'*n + 'y' + later)
    n0 = len(tape); pos, st = 2, 'A'
    for _ in range(10**6):
        while pos >= len(tape): tape.append('0')
        s = tape[pos]
        if s == 'W': break
        w, d, st = T[st][s]; tape[pos] = w; pos += 1 if d == 'R' else -1
    else: raise RuntimeError('fuel')
    assert st == 'B'
    got = ''.join(tape)
    want = 'W' + body + '1'*(hist + skip + 2 + n + 1) + later + expect(body, n + 1)
    assert got.rstrip('0') == want, (body, n, got, want)
    ok += 1
print('cycles checked:', ok)
