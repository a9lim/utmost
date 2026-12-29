"""Proved universal 1-ending funnels and structural diagnostics for (O1).

Uses the verified sound suffix abstraction (abs_F, abs_G) from prove_o2.py to:
  1. Prove universal 1-ending suffixes s (every X ++ s hits E, H, or .* CORE0).
  2. Verify the regular over-approximation grammar (R_G, R_F) of Im(G), Im(F).
  3. Verify the G^3(X) suffix lemma closing 0^7 1 (<=24 visits) and 00 1^4 (<=25 visits).
"""
from fg import F, G
from prove_o2 import abs_F, abs_G

CORE0 = (1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 1)


def prove_universal(s, closed_list, max_steps=35, max_width=400):
    cur = {s}
    for step in range(max_steps):
        cur = {
            x for x in cur
            if not any(len(x) >= len(p) and x[-len(p) :] == p for p in closed_list)
        }
        if not cur:
            return step
        nxt = set()
        for x in cur:
            nxt |= abs_F(x)
        sl = sorted(nxt, key=len)
        pr = []
        for x in sl:
            if not any(len(x) >= len(p) and x[-len(p) :] == p for p in pr):
                pr.append(x)
        if len(pr) > max_width:
            return None
        cur = set(pr)
    return None


def check_universal_funnels():
    closed = [CORE0]
    targets = [
        ("1^6", (1,) * 6),
        ("0^6 1 00 111", (0,) * 6 + (1, 0, 0, 1, 1, 1)),
        ("0^6 1 00 1", (0,) * 6 + (1, 0, 0, 1)),
        ("0^8 1", (0,) * 8 + (1,)),
        ("111 000 1 00 111", (1, 1, 1, 0, 0, 0, 1, 0, 0, 1, 1, 1)),
        ("00 11 000 1 00 111", (0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 1, 1, 1)),
        ("1 000 1 00 111", (1, 0, 0, 0, 1, 0, 0, 1, 1, 1)),
        ("(0011001)^2", (0, 0, 1, 1, 0, 0, 1) * 2),
    ]
    print("[1] Proved universal 1-ending funnels (for ALL prefixes X in {0,1}*):")
    for name, s in targets:
        k = prove_universal(s, closed)
        assert k is not None, f"Failed to prove {name}"
        closed.append(s)
        print(f"    {name:20s}: PROVED in <= {k:2d} steps to prior closed set")


def check_G3_lemma():
    """Verify G^3(X) always ends in 000, 0011, or 111 (when not E/H), closing X ++ 0^7 1 and X ++ 00 1^4."""
    allowed = {(0, 0, 0), (0, 0, 1, 1), (1, 1, 1)}
    checked = 0
    for L in range(0, 15):
        for m in range(1 << L):
            X = tuple(((m >> (L - 1 - i)) & 1) for i in range(L))
            g1 = G(X)
            g2 = G(g1) if g1 not in ("E", "H") else g1
            g3 = G(g2) if g2 not in ("E", "H") else g2
            if g3 not in ("E", "H"):
                assert any(len(g3) >= len(p) and g3[-len(p) :] == p for p in allowed), (
                    f"G^3(X) violated: X={X}, g3={g3}"
                )
            checked += 1
    print(f"[2] G^3(X) in Sigma*(000 | 0011 | 111) verified on all {checked} words (L<=14): 0 violations")


def in_RG_RF(w):
    """Check membership in R_F = R_G 00 | R_G 001 | R_F 1, R_G = Sigma* 000 | R_G 1 | R_F 00."""
    n = len(w)
    rg = [False] * (n + 1)
    rf = [False] * (n + 1)
    for i in range(1, n + 1):
        if i >= 3 and w[i - 3 : i] == (0, 0, 0):
            rg[i] = True
        if w[i - 1] == 1 and rg[i - 1]:
            rg[i] = True
        if i >= 2 and w[i - 2 : i] == (0, 0) and rf[i - 2]:
            rg[i] = True
        if i >= 2 and w[i - 2 : i] == (0, 0) and rg[i - 2]:
            rf[i] = True
        if i >= 3 and w[i - 3 : i] == (0, 0, 1) and rg[i - 3]:
            rf[i] = True
        if w[i - 1] == 1 and rf[i - 1]:
            rf[i] = True
    return rg[n], rf[n]


def check_regular_image():
    cnt = 0
    for L in range(0, 15):
        for m in range(1 << L):
            w = tuple(((m >> (L - 1 - i)) & 1) for i in range(L))
            gw, fw = G(w), F(w)
            if gw not in ("E", "H"):
                assert in_RG_RF(gw)[0], f"G({w})={gw} not in R_G"
            if fw not in ("E", "H"):
                assert in_RG_RF(fw)[1], f"F({w})={fw} not in R_F"
            cnt += 1
    print(f"[3] Regular image inclusion G(w) in R_G, F(w) in R_F verified on all {cnt} words (L<=14): 0 violations")


if __name__ == "__main__":
    check_universal_funnels()
    check_G3_lemma()
    check_regular_image()
    print("ALL (O1) FUNNEL & IMAGE CHECKS PASSED.")
