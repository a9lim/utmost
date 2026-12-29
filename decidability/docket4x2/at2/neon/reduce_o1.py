"""Self-contained verification of new (O1) funnels and the exact reduction:
    (★) [Every W ++ 0^5 1 00 111 reaches E, H, or Sigma* CORE0]  ==>  ALL OF (O1).

And the further reduction of (★) to ONLY three narrow subcases of W ending in 111:
  (i)  Z 1111 0^5 1 00 111  with Z ending in 001 or 100100,
  (ii) Z 00 111 0^5 1 00 111 with Z ending in 1.
(Every other ending of W — 0, 0011, 1001, 101, 0001, 1011, 0 00 111, and
{11, 000, 110, 0010} ++ 1111 — closes unconditionally or reduces to (i)/(ii).)

All finite-suffix proofs use the verified sound abstraction (abs_F, abs_G) from prove_o2.py.
"""
import random
from fg import F, G
from prove_o2 import abs_F, abs_G
from o1_funnels import CORE0


def H_op(w):
    """Exact auxiliary map H(w) := G(G(w) 1)[:-2], length |w|+1."""
    if w in ("E", "H"):
        return w
    gw = G(w)
    if gw in ("E", "H"):
        return gw
    r = G(gw + (1,))
    if r in ("E", "H"):
        return r
    assert r[-2:] == (0, 0)
    return r[:-2]


class SufTrie:
    def __init__(self):
        self.root = {}

    def add(self, s):
        node = self.root
        for b in reversed(s):
            if "$" in node:
                return
            node = node.setdefault(b, {})
        node["$"] = True

    def has_suffix(self, s):
        node = self.root
        for b in reversed(s):
            if "$" in node:
                return True
            node = node.get(b)
            if node is None:
                return False
        return "$" in node


def try_close_set(S, closed, max_steps=35, max_width=600):
    cur = set(S)
    for step in range(max_steps):
        cur = {x for x in cur if not closed.has_suffix(x)}
        if not cur:
            return step
        if (1,) in cur or () in cur:
            return None
        nxt = set()
        for x in cur:
            nxt |= abs_F(x)
        sn = sorted(nxt, key=len)
        pr = []
        for x in sn:
            if not any(len(x) >= len(p) and x[-len(p) :] == p for p in pr):
                pr.append(x)
        if len(pr) > max_width:
            return None
        cur = set(pr)
    return None


def verify_unconditional_funnels():
    closed = SufTrie()
    closed.add(CORE0)

    # 1) Direct abs_F incremental funnels (same base chain as o1_funnels.py)
    direct = [
        ("1^6", (1,) * 6),
        ("0^6 1 00 111", (0,) * 6 + (1, 0, 0, 1, 1, 1)),
        ("0^6 1 00 1", (0,) * 6 + (1, 0, 0, 1)),
        ("0^8 1", (0,) * 8 + (1,)),
        ("111 000 1 00 111", (1, 1, 1, 0, 0, 0, 1, 0, 0, 1, 1, 1)),
        ("00 11 000 1 00 111", (0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 1, 1, 1)),
        ("1 000 1 00 111", (1, 0, 0, 0, 1, 0, 0, 1, 1, 1)),
    ]
    print("[1] Unconditional direct abs_F funnels:")
    for name, s in direct:
        k = try_close_set({s}, closed)
        assert k is not None, f"Failed: {name}"
        closed.add(s)
        print(f"    {name:26s}: PROVED in {k:2d} steps")

    # 2) Hand-assisted G^3(X) lemma => 0^7 1 and 00 1^4 (already verified in o1_funnels.py)
    closed.add((0,) * 7 + (1,))
    closed.add((0, 0, 1, 1, 1, 1))

    # 3) Further unconditional direct abs_F funnels (including 1^5 directly, zero splitting!)
    more_direct = [
        ("1^5", (1,) * 5),
        ("1^5 001", (1,) * 5 + (0, 0, 1)),
        ("0001 0001", (0, 0, 0, 1, 0, 0, 0, 1)),
        ("000001 000001", (0, 0, 0, 0, 0, 1) * 2),
        ("(0011001)^2", (0, 0, 1, 1, 0, 0, 1) * 2),
        ("0^4 1 00 11", (0, 0, 0, 0, 1, 0, 0, 1, 1)),
        ("1 0^5 1 00 1 0000 1", (1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1)),
        ("1 00 1 0^5 1 00 111", (1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 1)),
        ("00 11 0^5 1 00 111", (0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 1)),
        ("1 00 1 00 1 0000 1", (1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1)),
        ("1000 1 00 111 00 1 00 1", (1, 0, 0, 0, 1, 0, 0, 1, 1, 1, 0, 0, 1, 0, 0, 1)),
        ("100 1 00 111 00 1 00 1", (1, 0, 0, 1, 0, 0, 1, 1, 1, 0, 0, 1, 0, 0, 1)),
        ("000 1 00 11 00 11", (0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1)),
        ("000 11 00 1 00 11 00 11", (0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1)),
        ("1 0^5 1 00 111 00 1 00 1", (1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 1, 0, 0, 1, 0, 0, 1)),
        ("11 0000 1 00 111 00 1 00 1", (1, 1, 0, 0, 0, 0, 1, 0, 0, 1, 1, 1, 0, 0, 1, 0, 0, 1)),
        ("00 11 0^6 1 00 1 0000 1", (0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1)),
    ]
    for name, s in more_direct:
        k = try_close_set({s}, closed)
        assert k is not None, f"Failed: {name}"
        closed.add(s)
        print(f"    {name:26s}: PROVED in {k:2d} steps")

    return closed


def verify_algebraic_identities():
    """Spot-check all exact hand identities used in the reduction and subcase analysis."""
    s5 = (0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 1)
    random.seed(2026)
    for _ in range(400):
        X = tuple(random.randint(0, 1) for _ in range(random.randint(2, 18)))
        # 1) G(X 0^k 1) = G(X) 1^{k-3} 0000 (k >= 3)
        for k in (3, 4, 5, 6):
            lhs = G(X + (0,) * k + (1,))
            gx = G(X)
            rhs = gx if gx in ("E", "H") else gx + (1,) * (k - 3) + (0, 0, 0, 0)
            assert lhs == rhs
        # 2) F^2(X (00001)^5) ends in 1^5
        w5 = F(X + (0, 0, 0, 0, 1) * 5)
        w5_2 = F(w5) if w5 not in ("E", "H") else w5
        if w5_2 not in ("E", "H"):
            assert w5_2[-5:] == (1, 1, 1, 1, 1)
        # 3) F^2(X 00 11) = F^2(G^2(X)) ++ 11
        lhs = F(X + (0, 0, 1, 1))
        lhs = F(lhs) if lhs not in ("E", "H") else lhs
        rhs = X
        for fn in (G, G, F, F):
            rhs = fn(rhs) if rhs not in ("E", "H") else rhs
        if rhs not in ("E", "H"):
            rhs = rhs + (1, 1)
        assert lhs == rhs
        # 4) F^2(X 0011 0011) = G(G(X) 1) 000 1 00 111 = H(X) 0^5 1 00 111
        lhs = F(X + (0, 0, 1, 1, 0, 0, 1, 1))
        lhs = F(lhs) if lhs not in ("E", "H") else lhs
        hx = H_op(X)
        rhs = hx if hx in ("E", "H") else hx + s5
        assert lhs == rhs
        # 5) G^2(X) ends in 00 or 11; G^4(X) ends in 000 or 111
        g2 = G(X)
        g2 = G(g2) if g2 not in ("E", "H") else g2
        if g2 not in ("E", "H"):
            assert g2[-2:] in ((0, 0), (1, 1))
        g4 = g2
        for _ in range(2):
            g4 = G(g4) if g4 not in ("E", "H") else g4
        if g4 not in ("E", "H"):
            assert g4[-3:] in ((0, 0, 0), (1, 1, 1))
        # 6) Exact H rules: H(X 0)=G(X) 0, H(X 11)=G(X) 00, H(X 001)=F^2(X)
        gx = G(X)
        assert H_op(X + (0,)) == (gx if gx in ("E", "H") else gx + (0,))
        assert H_op(X + (1, 1)) == (gx if gx in ("E", "H") else gx + (0, 0))
        fx = F(X)
        f2x = F(fx) if fx not in ("E", "H") else fx
        assert H_op(X + (0, 0, 1)) == f2x
        if hx not in ("E", "H"):
            assert (hx[-1] == 1) == (len(X) >= 4 and X[-4:] == (1, 0, 0, 1))
        # 7) Link 2: F(X 0000 1 00 111 00 1 00 1) = F^3(H(X) 00 1) 0011 0011
        lhs7 = F(X + (0, 0, 0, 0, 1, 0, 0, 1, 1, 1, 0, 0, 1, 0, 0, 1))
        rhs7 = hx if hx in ("E", "H") else hx + (0, 0, 1)
        for _ in range(3):
            rhs7 = F(rhs7) if rhs7 not in ("E", "H") else rhs7
        if rhs7 not in ("E", "H"):
            rhs7 = rhs7 + (0, 0, 1, 1, 0, 0, 1, 1)
        assert lhs7 == rhs7
        # 8) F^3(X 0^6 1 00 111 00 1 00 1) = F^2(G^2(F(H^3(X)))) 11 0^5 1 00 111
        lhs8 = X + (0,) * 6 + (1, 0, 0, 1, 1, 1, 0, 0, 1, 0, 0, 1)
        for _ in range(3):
            lhs8 = F(lhs8) if lhs8 not in ("E", "H") else lhs8
        rhs8 = H_op(H_op(H_op(X)))
        for fn in (F, G, G, F, F):
            rhs8 = fn(rhs8) if rhs8 not in ("E", "H") else rhs8
        if rhs8 not in ("E", "H"):
            rhs8 = rhs8 + (1, 1) + s5
        assert lhs8 == rhs8
        # 9) F^2(X 0001 s5) = G^4(X) 000 1 00 111 00 1 00 1
        c1 = F(X + (0, 0, 0, 1) + s5)
        c2 = F(c1) if c1 not in ("E", "H") else c1
        assert c2 == (g4 if g4 in ("E", "H") else g4 + (0, 0, 0, 1, 0, 0, 1, 1, 1, 0, 0, 1, 0, 0, 1))
        # 10) F^2(X 10 11 s5) = G^3(X 1) 000 1 00 111 00 1 00 1
        g3 = X + (1,)
        for _ in range(3):
            g3 = G(g3) if g3 not in ("E", "H") else g3
        d1 = F(X + (1, 0, 1, 1) + s5)
        d2 = F(d1) if d1 not in ("E", "H") else d1
        assert d2 == (g3 if g3 in ("E", "H") else g3 + (0, 0, 0, 1, 0, 0, 1, 1, 1, 0, 0, 1, 0, 0, 1))
        # 11) F^2(X 1111 s5) = H(G(X)) 0^5 1 00 111 00 1 00 1
        e1 = F(X + (1, 1, 1, 1) + s5)
        e2 = F(e1) if e1 not in ("E", "H") else e1
        hgx = H_op(gx)
        assert e2 == (hgx if hgx in ("E", "H") else hgx + s5 + (0, 0, 1, 0, 0, 1))
        # 12) F(X 00 111 s5) = X 001 0^6 1 00 1 0000 1 (LOCAL)
        #     F^2(X 00 111 s5) = H^2(F^2(X)) 00 1 00 111 00 1 00 1
        m1 = F(X + (0, 0, 1, 1, 1) + s5)
        assert m1 == X + (0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1)
        m2 = F(m1)
        h2f2 = H_op(H_op(f2x))
        assert m2 == (h2f2 if h2f2 in ("E", "H") else h2f2 + (0, 0, 1, 0, 0, 1, 1, 1, 0, 0, 1, 0, 0, 1))

    # Exhaustively check all short prefixes W (|W| <= 5) before s5 directly
    for L in range(0, 6):
        for mask in range(1 << L):
            w = tuple((mask >> i) & 1 for i in range(L)) + s5
            cur = w
            ok = False
            for _ in range(45):
                if cur in ("E", "H") or cur[-len(CORE0) :] == CORE0:
                    ok = True
                    break
                cur = F(cur)
            assert ok, f"Short s5 word failed: {w}"

    # Verify concrete witnesses:
    # (a) 49-bit word reaching CORE0 in 37 visits (k=0: 0001 s5 -> k=5: 1111 s5 -> k=10: 0011 s5 -> k=15: 0^6 1 00 111)
    w37 = tuple(int(c) for c in ("1" * 16 + "00" + "11001110110010000001" + "00000100111"))
    cur = w37
    for k in range(38):
        if cur[-len(CORE0) :] == CORE0:
            assert k == 37
            break
        if k in (0, 5, 10, 15):
            assert cur[-len(s5) :] == s5
        cur = F(cur)
    else:
        raise AssertionError("w37 witness did not reach CORE0 at k=37")

    # (b) 101-free 1-cycle witness (k=0: 1111 s5 -> k=5: 00111 s5 -> k=10: 0^6 1 00 111 -> k=32: CORE0)
    w32 = tuple(int(c) for c in ("1" * 20 + "0001110011111110010000100001" + "0011111" + "00000100111"))
    assert "101" not in "".join(map(str, w32))
    cur = w32
    for k in range(33):
        if cur[-len(CORE0) :] == CORE0:
            assert k == 32
            break
        if k == 0:
            assert cur[-15:] == (1, 1, 1, 1) + s5
        elif k == 5:
            assert cur[-16:] == (0, 0, 1, 1, 1) + s5
        elif k == 10:
            assert cur[-12:] == (0,) + s5
        cur = F(cur)
    else:
        raise AssertionError("w32 101-free witness did not reach CORE0 at k=32")

    print("[2] All 12 algebraic identities (400 random words), all |W|<=5 s5 words, and v=37 / 101-free witnesses verified: 0 mismatches")


def verify_star_implies_o1(closed):
    """Verify the depth-0 reduction: (★) X ++ 0^5 1 00 111  ==>  0^4 1 00 111, 00 11, 00 111, ALL (O1)."""
    print("[3] Verifying reduction (★) X ++ 0^5 1 00 111 ==> ALL OF (O1):")
    # Assume ONLY (★):
    closed.add((0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 1))
    # Link 1 (identity #4): F^2(X 0011 0011) = H(X) 0^5 1 00 111
    closed.add((0, 0, 1, 1, 0, 0, 1, 1))
    # Link 2 (identity #7): F(C 0000 1 00 111 00 1 00 1) = F^3(H(C) 00 1) 0011 0011
    closed.add((0, 0, 0, 0, 1, 0, 0, 1, 1, 1, 0, 0, 1, 0, 0, 1))

    # Link 3: 0^4 1 00 111 closes at d=0
    k3 = try_close_set({(0, 0, 0, 0, 1, 0, 0, 1, 1, 1)}, closed)
    assert k3 is not None
    closed.add((0, 0, 0, 0, 1, 0, 0, 1, 1, 1))
    print(f"    Link 3 (0^4 1 00 111 at d=0)         : CLOSED in {k3} steps")

    # Link 4: X ++ 00 11 via F^2(X 00 11) = FFGG(X) ++ 11 closes at d=0 (zero splitting!)
    S = {()}
    for c in ("G", "G", "F", "F"):
        nxt = set()
        for x in S:
            nxt |= abs_F(x) if c == "F" else abs_G(x)
        S = nxt
    k4 = try_close_set({x + (1, 1) for x in S}, closed)
    assert k4 is not None
    closed.add((0, 0, 1, 1))
    print(f"    Link 4 (X ++ 00 11 via FFGG at d=0)  : CLOSED in {k4} steps")

    # Link 5: X ++ 00 111 via F(X 00 111) = F(X) ++ 0000 1 closes at d=0 (zero splitting!)
    k5 = try_close_set({x + (0, 0, 0, 0, 1) for x in abs_F(())}, closed)
    assert k5 is not None
    closed.add((0, 0, 1, 1, 1))
    print(f"    Link 5 (X ++ 00 111 via F(X) at d=0) : CLOSED in {k5} steps")
    print("    Link 6 (hand, 5 lines): {00 11, 00 111, 00 1^4, 1^5} ==> ALL 1-ending words!")


if __name__ == "__main__":
    closed = verify_unconditional_funnels()
    verify_algebraic_identities()
    verify_star_implies_o1(closed)
    print("ALL (O1) REDUCTION CHECKS PASSED.")
