# The extent family: visits ended by induction on the extent of the word

Started 2026-12-28 (overnight lane on the machines whose visits are not
shown to end). Starts from `gtli.py` and section 5 of
[`4x2-remaining.md`](4x2-remaining.md). Marks: **[ran]**, **[hand]**,
**[lean]**, **[open]**.

## Log

### 0. Plan [hand]

Lean in a file of its own (`lean/Utmost/Extent.lean`), one table with
end-marked words and growth bounds for V', W and A alike, borrowing Walk's
escapes and `bsim` (through a `Walk.Cert` holding only `esc`, `tcs`,
`bfuel`). Certificates from a Python script that computes exactly what the
kernel checks (`extcert.py`), not from `gtli.py`.

One soundness gap in `gtli.py` to close on the way: a call edge whose growth
bound is "any" (`CAP`) gets weight 100 there, which a cycle can't get past
but an acyclic path can; the potential argument then has no bound on the
extent of the sub-visit's word. Here such an edge passes only if its target
is an exact word (`$`), whose extent is known: `ext f * B + pot f <
lo κ * B + pot κ`, with `lo κ` the least extent of a word with key `κ`.

### 1. `extcert.py`: gtli with the kernel's definitions [ran]

[`extcert.py`](../docket4x2/extcert.py) recomputes gtli's argument with the
definitions planned for Lean: words `(p, e)` (`e` false: exactly `p` up to
blanks; true: prefix `p` and a nonblank past it), `cons`, `heads`, full keys
(`ext ≤ K`: the exact word; else the first `K` cells and `+`), refinement of a
coarse word into the full keys it can be, growth bounds capped at 4. The
potential is one number per full key (`pot`), with `B` = number of full keys
+ 1 and the kernel's edge condition `pot f + G * B < pot k + B` (or the exact
route above); found by longest paths on strongly connected components.

On the 625 (`gtli.py`'s sweep list), K = 7, both sides: **137** pass, against
`gtli.py`'s 127; 117 in common. The 10 that `gtli.py` passes and this does
not all have a sub-visit after growth "any" on a `+` word, the unsound edge;
the 20 this passes and `gtli.py` does not are the exact route.

On all 1,550 (`4x2-remaining-after-walkref.tsv`), K = 7, 30 s for the 625
and 75 s for all:

| bucket (better side, walkref) | pass |
|---|---|
| A fails | **137** of 850 |
| more than 64 tails | **133** of 563 |
| a tail visit does not end | 4 of 62 |
| visit cell graph cycle | 6 of 43 |
| walk cell graph cycle | 0 of 32 |
| total | **280** of 1,550 |

So the end marker helps the walk's A as well: 137 of the A lane's 850 pass
here. Sweep [`4x2-extent-sweep.tsv`](../data/4x2-extent-sweep.tsv), pass
list [`4x2-extent-pass.tsv`](../data/4x2-extent-pass.tsv) (first side that
passes). Kernel cost estimate (nodes the recursions visit): 2,756 on
average, 8,289 at most.
