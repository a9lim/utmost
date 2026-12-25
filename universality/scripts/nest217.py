# From an arbitrary 2-tag system S to a family program S' whose runs satisfy (D).
# Symbol b of S is the segment [b0, mu, b1]; reading b0 then b1 (two addresses
# of b's family) puts out the segments of P(b) and one inert block B.
import random, sys
sys.path.insert(0, __file__.rsplit("/", 1)[0])
from sim217n import abstract, start, norm
from sim217 import step

def compile_system(prods):
    """prods: productions of symbols 0..k-2 (nonempty); symbol k-1 halts.
    Returns (fams, seg, names) with seg(b) the segment of symbol b. The layout
    is the one of `compile` in lean/Universality/M2N17.lean: every symbol has a
    family, the halting one included (it is never used)."""
    k = len(prods) + 1
    P = prods + [[]]
    base = [8]
    for b in range(k): base.append(base[b] + 3 * len(P[b]) + 5)
    mu = base[k]; om, H = mu + 1, mu + 3
    t, w = 2, 4
    def seg(b): return [H, mu, H] if b == k - 1 else [base[b], mu, base[b] + 3 * len(P[b]) + 2]
    fams = [[1], [mu - 1], [mu - 1, w, t]]
    for b in range(k):
        g = [x for c in P[b] for x in seg(c)] + [om, mu]
        fams.append([g[0] - 1] + g[1:] + [w, t])
    fams.append([mu - 1, mu])
    return fams, seg, dict(mu=mu, om=om, H=H, t=t, w=w)

def decode(word, names, segs):
    out = []; i = 0
    while i < len(word):
        if word[i] == names["mu"]:
            assert word[i + 1] == names["mu"]; i += 2
        elif word[i] == names["om"]:
            assert word[i:i + 6] == [names["om"], names["mu"], names["w"], names["t"], names["w"] + 1, names["t"]]; i += 6
        else:
            out.append(segs[tuple(word[i:i + 3])]); i += 3
    return out

def run(prods, w, max_steps):
    """Run S and S' side by side on the abstract level. Returns 'halt' or 'running'."""
    k = len(prods) + 1
    fams, seg, names = compile_system(prods)
    segs = {tuple(seg(b)): b for b in range(k)}
    word = [x for b in w for x in seg(b)]
    st = frozenset(); top = len(fams) - 1
    sw = list(w)
    for _ in range(max_steps):
        # one step of S
        if len(sw) < 2: return "short"
        if sw[0] == k - 1: s_halts = True
        else: s_halts = False; sw_next = sw[2:] + prods[sw[0]]
        # S' up to and including the reads of the active segment and the skipped one
        assert decode(word, names, segs) == sw
        reads = 0
        while True:
            a = abstract(fams, word[0], st - {top})     # the top family is exempt
            assert a is not None, ("illegal read", word[0], sorted(st))
            if a == "halt":
                assert s_halts and word[0] == names["H"]; return "halt"
            out, fam = a
            word = word[2:] + out; st = st ^ {fam}
            if not (st - {top}) and len(word) >= 3 and tuple(word[:3]) in segs and decode(word, names, segs) == sw_next:
                break
            reads += 1; assert reads < 10_000_000
        assert not s_halts
        sw = sw_next
    return "running"

def machine_run(prods, w, max_cycles):
    """R17 itself on the encoding of S': whole-tape equality at every cycle of S'."""
    from sim217 import T, IL, BL
    from sim217n import layout, enc
    k = len(prods) + 1
    fams, seg, names = compile_system(prods)
    word = [x for b in w for x in seg(b)]
    st = frozenset(); top = len(fams) - 1; z = 0
    pad = 200_000
    def tape_of(z, st, word): return [IL] * z + [BL] + layout(fams, st), enc(word)
    L, R = tape_of(0, st, word)
    tape = [0] * pad + L[::-1] + R + [0] * pad      # L is written from the head outwards
    left0 = pad + len(L)                            # index of the first word cell at z = 0
    head = left0; q = 0
    for cyc in range(max_cycles):
        a = abstract(fams, word[0], st - {top})
        assert a is not None
        if a == "halt":
            for _ in range(200_000_000):
                act = T[(q, tape[head])]
                if act is None: return ("halt", cyc)
                tape[head] = act[0]; head += 1 if act[1] == "R" else -1; q = act[2]
            raise AssertionError("no halt")
        out, fam = a
        z2 = z + word[0] + word[1] + 2
        word = word[2:] + out; st = st ^ {fam}
        L, R = tape_of(z2, st, word)
        want_head = left0 + z2
        lo = want_head - len(L); want = L[::-1] + R
        for _ in range(400_000_000):
            act = T[(q, tape[head])]
            assert act is not None, "early halt"
            tape[head] = act[0]; head += 1 if act[1] == "R" else -1; q = act[2]
            if q == 0 and head == want_head and tape[lo:lo + len(want)] == want:
                assert not any(tape[:lo]) and not any(tape[lo + len(want):]); break
        else: raise AssertionError("boundary not reached")
        z = z2
    return ("running", max_cycles)

if __name__ == "__main__":
    if len(sys.argv) > 1 and sys.argv[1] == "machine":
        random.seed(9)
        for trial in range(int(sys.argv[2])):
            k = random.randint(2, 3)
            prods = [[random.randint(0, k - 1) for _ in range(random.choice([1, 2, 3]))] for _ in range(k - 1)]
            w = [random.randint(0, k - 1) for _ in range(random.randint(2, 3))]
            print(prods, w, run(prods, w, 6), machine_run(prods, w, int(sys.argv[3])), flush=True)
        sys.exit()
    random.seed(5); res = {}
    for trial in range(300):
        k = random.randint(2, 5)
        prods = [[random.randint(0, k - 1) for _ in range(random.choice([1, 1, 2, 3, 3, 4]))] for _ in range(k - 1)]
        w = [random.randint(0, k - 1) for _ in range(random.randint(2, 6))]
        try: r = run(prods, w, 25)
        except AssertionError as e: r = "FAIL " + str(e.args[:1])
        res[r] = res.get(r, 0) + 1
    print(res)
