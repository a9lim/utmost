"""Small derivation generator for the common trit evaluator, with a suffix variable."""

from tripending import q
from triring import S, P, B, k


def plus(x, m=1):
    for _ in range(m):
        x = q(x) if x.strip("0-") else "1" * x.count("0") + "-" * (x.count("-") + 1)
    return x


def val(w, leaf=None, debug=False, end="x"):
    if debug:
        print("work", w)
    if leaf and w == leaf[0]:
        return (*leaf[1:3], "h")
    if not w or w[0] == "-":
        raise RuntimeError("need", w)
    a, x = w[0], w[1:]
    if a == "2":
        return "D", "2" + plus(x), "(.marker (act := jump b) " + word(x, end) + ")"
    t, u, p = val(x, leaf, debug, end)
    if a == "0":
        if t == "D":
            return "D", plus(u, 2), "(.zeroMore " + p + ")"
        t, v, f = val("1" + u, leaf, debug, "y" if " h" in p or p == "h" else end)
        return t, v, "(.zeroExit " + p + " " + f + ")"
    if t == "N":
        return "D", "1" + plus(u), "(.oneExit " + p + ")"
    t, v, f = val(u, leaf, debug, "y" if " h" in p or p == "h" else end)
    return (
        ("N" if t == "D" else "D"),
        ("" if t == "D" else "0") + v,
        "(.oneMore " + p + " " + f + ")",
    )


def word(w, x="e"):
    for a in reversed(w):
        x = "(" + ("jump b" if a == "-" else "oit"[int(a)]) + " " + x + ")"
    return x


def emit():
    leaf = S + "-", "N", P
    H = "11010200"
    T = "11011221"
    header = (
        """import Decidability.M4N2.Gliders.T19M7.Trits.TriLoop

/-!
# An exact transducer on an arbitrary row of trit blocks

The proof terms for individual blocks are emitted by triformal.py.
Only the four common call constructors for nonempty input are needed
besides the marker and a single hypothesis for the rest of the row.
-/
namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Row
open W Result Suffix

variable {b x y : W}

def Ready (b x y : W) := EvalT (jump b) """
        + word(S, "(jump b x)")
        + " (exit "
        + word(P, "y")
        + ")\n"
    )
    print(header)
    print("def Code (a d : W) := ∀ {b x y}, Ready b x y → Ready b (cat a x) (cat d y)\n")
    import textwrap

    def proof(term):
        print("  exact", textwrap.fill(term, 94, subsequent_indent="    ", break_long_words=False))
        print()

    for b in [B, "1110122", "11010221", "010010200", "002201101", "010010220"]:
        tag, res, p = val(S + plus(b), leaf)
        assert tag == "N" and res.startswith(P)
        d = res[len(P) :]
        print(f"/-- {b} ↦ {d}. -/")
        print("theorem block" + b + " : Code " + word(b) + " " + word(d) + " := by")
        print("  intro b x y h\n  unfold Ready at *")
        proof(p)
    tag, r, p = val(S + plus(T))
    assert tag == "N" and r.startswith(P)
    D = r[len(P) :].strip("-")
    print("def tailIn (x : W) :=", word(T, "x"))
    print("def tailOut (b x : W) :=", word(D, "(jump b (jump b x))"))
    print("theorem final (b x : W) : Ready b (tailIn x) (tailOut b x) := by\n  unfold Ready")
    proof(p)
    tag, r, p = val(H, leaf)
    assert tag == "D"
    print("def input (x : W) :=", word(H, "x"))
    print("def output (y : W) :=", word(r, "y"))
    print(
        "theorem send (h : Ready b x y) : EvalT (jump b) (input x) (nextW (output y)) := by\n  unfold Ready at h"
    )
    proof(p)
    print("end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Row")


if __name__ == "__main__":
    emit()
