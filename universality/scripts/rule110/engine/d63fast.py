"""CA-only tools for R110D63's event, on ints (fast enough for long runs).
E(x): row x ends 011 and the trailing run of 1s of next(x) has 00 in front
(cells outside the row count as 0; d63.py's tape has no left pad, and its
(*) differs from E only on rows whose image is all 1s, which happen only in
the first few rounds of rows a few cells wide).  blocks(): the wall's s/l
string."""
def step(x): return (x ^ (x << 1)) | (x & ~(x >> 1))
def E_at(x, y):
    if x & 7 != 3: return False
    k = (~y & (y + 1)).bit_length() - 1      # trailing ones of y
    return k >= 2 and (y >> k) & 3 == 0
def first_E(row, T):
    x = int(row, 2) if isinstance(row, str) else row
    for t in range(T):
        y = step(x)
        if E_at(x, y): return t
        x = y
    return None
def blocks(row, T):
    x = int(row, 2); s = []
    for t in range(T):
        x = step(x)
        e = x & 7
        if e == 5: s.append('s')
        elif e == 1: s.append('l')
    return ''.join(s)
def dev(row, T, k=6):
    x = int(row, 2); ws = []
    for _ in range(T + 1):
        ws.append(x & ((1 << k) - 1)); x = step(x)
    return [t for t in range(10, T + 1) if ws[t] != ws[t - 7]]
