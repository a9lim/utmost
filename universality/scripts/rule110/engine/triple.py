"""Cook's gun from Martinez et al.'s triple collision D1 + C1 + Ebar
(IJUC 2005/6 App. A.1; Hajizadeh-Lawrence arXiv:2612.35115 Sec. 9: ether
spacings (1,1) and (4,5) of 1..6 build the gun). Phase strings in the
f1_1 ether rotation e = 11111000100110 (arXiv:0706.3348 App. A)."""
import sys
E = '11111000100110'
D1 = '1111100010011011111100110'      # D1(C,f3_1)
C1 = '111110000'                      # C1(A,f1_1)
EB = '111110111111011111010'          # Ebar(B,f1_1)

def step(x, m):
    return ((x ^ (x << 1)) | (x & ~(x >> 1))) & m

def run(a, b, steps=1500, pad=200):
    row = E * pad + D1 + E * a + C1 + E * b + EB + E * pad
    n = len(row); x = int(row, 2); m = (1 << n) - 1
    hist = []
    for t in range(steps):
        x = step(x, m)
        hist.append(x)
    return row, hist, n

def gun_check(hist, n, T=77, d=-20, lo_frac=0.3, hi_frac=0.7):
    """Is the middle window periodic under (77, -20) at the end?"""
    a, b = hist[-1 - T], hist[-1]
    # bit b = cell n-1-b; moving left by 20 cells = bit index +20
    lo, hi = int(n * lo_frac), int(n * hi_frac)
    mask = ((1 << hi) - 1) ^ ((1 << lo) - 1)
    return (a << 20) & mask == b & mask

if __name__ == '__main__':
    for a in range(1, 7):
        for b in range(1, 7):
            row, hist, n = run(a, b)
            print(a, b, 'gun' if gun_check(hist, n) else '-')

def gun_local(hist, n, T=77):
    """Longest run of cells where row(t) == row(t-77) moved 20 left, among
    cells that are not plain ether in row(t)."""
    a, b = hist[-1 - T], hist[-1]
    sa = format(a, '0%db' % n); sb = format(b, '0%db' % n)
    # row t cell i == row t-77 cell i+20
    best = run_ = 0
    for i in range(n - 20):
        if sb[i] == sa[i + 20]:
            run_ += 1; best = max(best, run_)
        else:
            run_ = 0
    # ether itself is (77,-20)-periodic? 4*77-20 = 288 = 20*14 + 8 -> no
    return best

if __name__ == '__main__':
    for a in range(1, 7):
        for b in range(1, 7):
            row, hist, n = run(a, b, steps=1200, pad=120)
            print(a, b, gun_local(hist, n))
