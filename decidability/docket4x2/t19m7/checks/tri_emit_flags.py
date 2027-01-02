import sys

from triflagpick import *
from tri_engine import bits, dat

modes = ("accept", "cycle", "returnD")


def definitions():
    print("inductive Mode\n | accept\n | cycle\n | returnD\n deriving DecidableEq\nopen Mode\n")
    print("def header : Bool → Mode → Word")
    for d, cs in enumerate(CHOSEN):
        for x, m in zip(cs, modes):
            print(f" | {str(bool(d)).lower()}, {m} => {bits(start(x))}")
    print("\ndef data : Bool → Mode → W → W")
    for d, cs in enumerate(CHOSEN):
        for x, m in zip(cs, modes):
            print(f" | {str(bool(d)).lower()}, {m} => tr {dat(x)}")
    print()


def proofs():
    for d, cs in enumerate(CHOSEN):
        for x, m in zip(cs, modes):
            for a in range(2):
                for b in (False, True):
                    j, t, v, w = states(x, a, b)
                    tag = {"h": "accept", "l": "cycle", "n": "returnD"}[t]
                    bv = "(i e)" if b else "e"
                    print(f"theorem c{d}_{m}_{a}{int(b)} :")
                    print(
                        f"    Reply {bv} (probe {bv} (data {str(bool(d)).lower()} {m} {bv}), code {str(bool(a)).lower()}) {tag} := by"
                    )
                    if t == "h":
                        print(f"  apply successAt {j} {bits(w)}")
                    elif t == "n":
                        print(f"  apply returnAt {j} (tr {dat(v)} e)")
                    else:
                        print(f"  apply cycleAt {j} {len(v) - 6} {bits(w)}")
                    print("  rfl\n")


if __name__ == "__main__":
    if len(sys.argv) != 2 or sys.argv[1] not in ("def", "proof"):
        raise SystemExit("Usage: python3 tri_emit_flags.py def|proof")
    {"def": definitions, "proof": proofs}[sys.argv[1]]()
