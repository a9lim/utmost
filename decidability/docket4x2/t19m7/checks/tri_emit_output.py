from tri_emit_flags import *


def defs():
    print("def token : Bool → Mode → Word")
    cases = []
    for d, cs in enumerate(CHOSEN):
        for x, m in zip(cs, modes):
            source = word(U + V + U if d else U * 4)
            for n, t, y, w in run("H", S + carry(x, False), source):
                if t == "H" and not y:
                    break
            assert t == "H" and not y
            print(f" | {str(bool(d)).lower()}, {m} => {bits(w)}")
            cases.append((n, (80 - len(w)) // 2))
    print("\ndef count : Bool → Mode → Nat")
    for d, (n, k) in enumerate(cases):
        print(f" | {str(bool(d // 3)).lower()}, {modes[d % 3]} => {k}")
    print("\ntheorem matched (d : Bool) (m : Mode) :")
    print("    To (probe e (data d m e), code d) (callT e,token d m) := by")
    print("  cases d <;> cases m")
    for n, k in cases:
        print(f"  · exact calcTo {n} rfl")


if __name__ == "__main__":
    defs()
