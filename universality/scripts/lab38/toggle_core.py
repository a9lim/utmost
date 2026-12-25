"""Toggle core for (3,8): count + unit carry + separator carry in 16 entries on
six symbols.  One cycle from the data front to a test wall; the appended cells
are compared with the parity rule.  Not a universal machine: no walk back.

symbols: 0 blank (left form of 1), 1, x (count's form of 1; left form of y),
         d = b< (left form of a marker), p = b> (rest marker), y separator, W wall (test only)
"""
import random
SYM = "01xdpyW"
TABLE = {
 'A': {'1':'xLA','0':'xLA','x':'0RA','d':'pLA','p':'dRA','y':'yLB'},
 'B': {'1':'0RB','0':'1LB','p':'dRD','d':'pLB','y':'xRB','x':'yLB'},
 'D': {'1':'0RD','p':'dRB','y':'xRD','0':'yLB'},
}
def run(prog, hist, data, fuel=10**7):
    """prog: string over 1,b listed from the wall to the data end. returns appended cells."""
    tape = ['W'] + ['p' if c == 'b' else '1' for c in prog] + ['1'] * hist + list(data)
    pos = 1 + len(prog) + hist
    n0 = len(tape)
    st = 'A'
    for _ in range(fuel):
        while pos >= len(tape): tape.append('0')
        s = tape[pos]
        if s == 'W':
            assert st == 'B', st
            body = ''.join(tape[1:n0])
            rest = ''.join(tape[n0:]).rstrip('0')
            return body, rest
        w, d, st = TABLE[st][s]
        tape[pos] = w
        pos += 1 if d == 'R' else -1
    raise RuntimeError("fuel")
def expect(prog, n):
    """cells left of the n-th b from the data end, emitted by parity of b's at or right of the cell"""
    cells = prog[::-1]            # from the data end
    out = []; m = 0; cut = None
    for i, c in enumerate(cells):
        if c == 'b': m += 1
        if cut is None:
            if c == 'b' and m == n: cut = i
            continue
        out.append('y' if m % 2 else '1')
    return None if cut is None else ''.join(out)
random.seed(1)
ok = 0
for t in range(3000):
    prog = ''.join(random.choice('1b') for _ in range(random.randint(1, 14)))
    nb = prog.count('b')
    if nb == 0: continue
    n = random.randint(1, nb)
    hist = random.randint(0, 4)
    later = ''.join(random.choice('11y') for _ in range(random.randint(0, 6)))
    data = '1' * n + 'y' + later
    body, rest = run(prog, hist, data)
    want = expect(prog, n)
    rest_body = ''.join('p' if c == 'b' else '1' for c in prog) + '1' * hist + data
    assert rest == want, (prog, n, rest, want)
    assert body == rest_body, (prog, n, body, rest_body)
    ok += 1
print("cycles checked:", ok)
