# C3' : a nest call starting past f0 is harmless when the visit escapes before any further
# nest call (escape ends the whole visit; the nest's subtree is then a parse chain).
# harmful(log, escaped, f0) -> list of offsets (start - f0) of harmful nests.
def harmful(log, escaped, f0):
    out = []
    for i, (e, q) in enumerate(log):
        if e == 'nest' and q + 2 > f0:
            if not escaped or any(e2 == 'nest' for e2, _ in log[i + 1:]):
                out.append(q + 2 - f0)
    return out
