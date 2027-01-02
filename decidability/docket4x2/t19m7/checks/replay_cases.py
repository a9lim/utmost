"""Emit the checked constants used in T19Replay.lean."""

from history import R, rawact, inst, residual, translate

TOGGLE = "000TTT000T00TT0"
SET = "00000T0T0T00TT000T"
OPEN = "0TTT0T0T00T"
CLOSE = "0T0T0T00"
FLAGS = ["11100001000100010", "1100000010"]
RECORDS = [rawact(t, R[3])[len(R[3]) :] for t in (TOGGLE, SET)]
REPLAY = [translate(t, 0) for t in RECORDS]
AFTER = inst(residual(OPEN, R[3])[:-1])


def bits(w):
    return "[" + ",".join("O" if b in "0T" else "I" for b in w) + "]"


def code(w):
    return bits(w.replace("0", "1"))


if __name__ == "__main__":
    for name, pair, conv in [
        ("write", [TOGGLE, SET], code),
        ("record", RECORDS, bits),
        ("action", REPLAY, code),
        ("flag", FLAGS, bits),
    ]:
        print(f"def {name} : Bool → Word")
        for b, t in zip(["false", "true"], pair):
            print(f"  | {b} => {conv(t)} -- {t}")
        print()
    for name, p in [("trigger", OPEN), ("after", AFTER), ("endTest", CLOSE)]:
        print(f"def {name} : Word := {code(p)} -- {p}")
