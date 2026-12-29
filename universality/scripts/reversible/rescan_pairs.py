"""Section 2's scan with the stricter growth test (the shortest final word at
least max(4|G|, 24) after 8 passes): an oscillation like 1 <-> 01 passed the
first test."""
import sys
import os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import eternal  # noqa: E402

eternal.GROW = (4, 24)
for name in sys.argv[1:]:
    h = eternal.scan_pairs(name, 2, 7, 3, 7, 8, strict=False)
    hs = [x for x in h if eternal.strict_ok(name, list(x[0]), x[1], tuple(int(c) for c in x[2]), 8)]
    print(name, 'loose', len(h), 'strict', len(hs))
    for x in h[:25]:
        print('  ', x, 'strict' if x in hs else '')
