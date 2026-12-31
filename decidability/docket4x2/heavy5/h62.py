"""Generate Heavy/H62/Orbit.lean from the excursion and block rules.

Run with Python 3 from the repository root.  The alphabet is extended by
# = train n, ~ = rest n, @ = blocks k.  We generalize a returned word as
soon as we recognize one of these patterns.  A failed match on an input
with symbolic counters is retried at zero and successor.  All successful
matches emit Lean terms, including the two membership proofs per case.
"""

from collections import Counter
from pathlib import Path

T, V, L = "0111", "011", "01111"
ENDS = ("", "0" + "1" * 7, "0" + "1" * 13)
MIN = 3
TARGET = Path("lean/Decidability/M4N2/Heavy/H62/Orbit.lean")


class Split(Exception):
    """The available prefix is too short to apply a rule uniformly."""


def scan(w):
    """Return phase, stripped output and a recipe for a proof of F."""
    if w == "#":
        return "c", "#", ("onTrain n",)
    if w == "1#":
        return "a", "1~", ("front n",)
    if w == "1~":
        return "d", "1#", ("bare n",)
    # pass0, pass7 and pass13. Prepending 01 gives one more F.od.
    if w.startswith(("111" + L + "@", L + L + "@")):
        add = w.startswith("0")
        tail = w.split("@")[1]
        for j, end in enumerate(ENDS):
            if not tail.startswith(end):
                continue
            t = tail[len(end):]
            if t != T * (len(t) // 4) + "#":
                continue
            out = L * (4 if j == 2 else 0) + "@" + ENDS[(j+1) % 3] + T*j + t
            rule = "pass" + ("0", "7", "13")[j] + " k " + arg("n", len(t) // 4)
            if add:
                rule = f"F.od ({rule})"
            return "d", ("111" if add else "1") + out, (rule,)
        raise Split(w)
    if any(c not in "01" for c in w[:2]):
        raise Split(w)
    if not w:
        return "d", "1", ("F.nil",)
    i = "o" if w[0] == "0" else "i"
    if w[1:2] != "1":
        rule = "F." + i + ("o" if len(w) > 1 else "")
        return ("a" if i == "i" else "d"), "1" + w[2:], (rule,)
    v = w[2:]
    q, x, _ = scan(v)
    rule = "F." + i + q
    if i == "o":
        return ("c", "01" + x, (rule, v)) if q == "a" else ("d", "11" + x, (rule, v))
    if q != "a":
        return "a", "11" + x, (rule, v)
    _, y, _ = scan("01" + x)
    return "d", "1" + y, (rule, v, "01" + x)


def outputs(w):
    q, x, _ = scan(w)
    d = ("0" if q == "d" else "1") + x
    if w.startswith("1"):
        b = "01" + scan(w[1:])[1]
    elif not w or w.startswith("0"):
        b = "1" + w[1:]
    else:
        raise Split(w)
    return b, d


def word(family, k, n, var_k=True, var_n=True):
    form, prefix, end = family
    if form == "fixed":
        return prefix
    mid = L * k + ("@" if var_k and form == "blocks" else "")
    return prefix + mid + end + T * n + ("#" if var_n else V)


def classify(w):
    if "~" in w:
        raise Split(w)
    p = w.replace("@", "").replace("#", V)
    family, k, n = ("fixed", p, ""), 0, 0
    if p.endswith(V):
        p = p[:-len(V)]
        while p.endswith(T):
            p = p[:-len(T)]
            n += 1
        family = ("train", p, "")
        for end in reversed(ENDS):
            if p.endswith(L * MIN + end):
                r = p[:len(p) - len(end)]
                while r.endswith(L):
                    r = r[:-len(L)]
                    k += 1
                family = ("blocks", r, end)
                break
    if word(family, k, n, "@" in w, "#" in w) != w:
        raise Split(w)
    return family, k, n


def closure():
    families = [("fixed", "", "")]
    cases = []

    def visit(u, k, n, var_k, var_n):
        w = word(u, k, n, var_k, var_n)
        try:
            b, d = map(classify, outputs(w))
        except Split:
            if var_k and k < MIN + 6:
                return "k", visit(u, k, n, False, var_n), visit(u, k+1, n, True, var_n)
            if var_n and n < 3:
                return "n", visit(u, k, n, var_k, False), visit(u, k, n+1, var_k, True)
            raise
        for v in (b[0], d[0]):
            if v not in families:
                families.append(v)
        return "leaf", w, b, d

    for u in families:
        if len(families) > 1000:
            raise ValueError("too many families")
        blocks = u[0] == "blocks"
        cases.append(visit(u, MIN if blocks else 0, 0, blocks, u[0] != "fixed"))
    return families, cases


def arg(name, k):
    return str(k) if not name else (f"({name}+{k})" if k else name)


def expr(w):
    if not w:
        return "[]"
    if w in ("#", "~"):
        return "(train n)" if w == "#" else "(rest n)"
    if w.startswith("@"):
        return f"(blocks k {expr(w[1:])})"
    name = "ones" if w.startswith("1") else "gap"
    v = w if name == "ones" else w[1:]
    tail = v.lstrip("1")
    return f"({name} {len(v) - len(tail)} {expr(tail)})"


def params(w, decl=False):
    vs = (" k" if "@" in w else "") + (" n" if "#" in w or "~" in w else "")
    return f" ({vs.strip()} : Nat)" if decl and vs else vs


def par(s):
    return f"({s})" if " " in s else s


def emit():
    families, cases = closure()
    patterns = [word(u, MIN if u[0] == "blocks" else 0, 0) for u in families]
    lines = ["import Decidability.M4N2.Heavy.H62.Blocks", "",
             "/-! Generated by `decidability/docket4x2/heavy5/h62.py`.",
             "The blank belongs to Orbit by s0. Each family has both excursions,",
             "and both output words belong to Orbit again. -/", "",
             "namespace Decidability.M4N2.Heavy.H62", "", "open Phase", "",
             "inductive Orbit : Word → Prop where"]
    for i, w in enumerate(patterns):
        lines.append(f"  | s{i}{params(w, True)} : Orbit {expr(w)}")

    # Share repeated subderivations in the proof DAG.
    uses = Counter()
    order = []

    def count(w):
        uses[w] += 1
        if uses[w] == 1:
            for v in scan(w)[2][1:]:
                count(v)
            order.append(w)

    def collect(case):
        if case[0] == "leaf":
            w = case[1]
            count(w)
            if w.startswith("1"):
                count(w[1:])
        else:
            collect(case[1])
            collect(case[2])

    for case in cases:
        collect(case)
    names = {}

    def proof(w):
        if w in names:
            return names[w] + params(w)
        rule, *args = scan(w)[2]
        return rule + "".join(" " + par(proof(v)) for v in args)

    lines += ["", "/-! ## Shared scans -/", ""]
    for w in order:
        q, x, recipe = scan(w)
        if uses[w] > 1 and len(recipe) > 1:
            name = f"f{len(names)}"
            lines.append(f"private theorem {name}{params(w, True)} : F {expr(w)} {q} {expr(x)} :=")
            lines.append("  " + proof(w))
            names[w] = name

    def member(w, target):
        u, k, n = target
        s = f".s{families.index(u)}"
        if u[0] == "blocks":
            s += " " + arg("k" if "@" in w else "", k - MIN)
        if u[0] != "fixed":
            s += " " + arg("n" if "#" in w else "", n)
        return s

    def branch(case, indent):
        var = case[0]
        if var != "leaf":
            lines.append(indent + f"cases {var} with")
            lines.append(indent + "| zero =>")
            branch(case[1], indent + "  ")
            lines.append(indent + f"| succ {var} =>")
            branch(case[2], indent + "  ")
            return
        _, w, b, d = case
        first = ".one " + par(proof(w[1:])) if w.startswith("1") else (".zero" if w else ".nil")
        lines.append(indent + f"exact ⟨{first} ({member(w, b)}),")
        lines.append(indent + f"  _, _, {proof(w)}, {member(w, d)}⟩")

    lines += ["", "/-! ## Closure -/"]
    for i, (w, case) in enumerate(zip(patterns, cases)):
        lines += ["", f"private theorem r{i}{params(w, True)} : Ready Orbit {expr(w)} := by"]
        branch(case, "  ")
    lines += ["", "set_option maxHeartbeats 2000000 in",
              "theorem stable : Stable Orbit := by", "  intro w h", "  cases h with"]
    for i, w in enumerate(patterns):
        lines.append(f"  | s{i}{params(w)} => exact r{i}{params(w)}")
    lines += ["", "theorem scans (w : Word) : ∃ q x, F w q x := stable.total .s0 w",
              "", "end Decidability.M4N2.Heavy.H62", ""]
    TARGET.write_text("\n".join(lines))


if __name__ == "__main__":
    emit()
