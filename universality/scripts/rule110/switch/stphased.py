"""phased() from st.LIB reference words (for gliders whose left-lane
insertion word does not settle at every phase, e.g. F, D1)."""
import sys
import arrive as AR
import st
from r110 import ES, from_str, to_str, step
_orig = AR.phased


def phased(name, k, margin=8):
    g = st.LIB[name]
    core = g.word.strip('0') if False else None
    s = ES * margin + g.word + ES * margin
    W = len(s); x = from_str(s); mask = (1 << W) - 1
    for _ in range(k):
        x = step(x, mask)
    r = to_str(x, W)
    mid = len(ES) * margin + len(g.word) // 2
    starts = [i for i in range(2 * k + 14, W - 2 * k - 28) if r[i:i + 14] == ES]
    a = max(i for i in starts if i < mid - 30)
    b = min(i for i in starts if i > mid + 30)
    return r[a:b]


def install(names):
    def ph(name, k, margin=8):
        return phased(name, k) if name in names else _orig(name, k, margin)
    AR.phased = ph
