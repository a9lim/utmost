# An exact test with one added bit

Fix any T19 state and any finite tape t. Write t·u for the same tape
with u appended to the explicitly stored strict right side. Keep the
head and all left cells unchanged.

The following three conditions are equivalent.

* T19 halts on both t and t·1.
* T19 halts on every t·u with u finite.
* T19 halts on t without stepping beyond its explicit right edge.

**There is a total algorithm deciding these conditions.** For a yes,
the whole computation is identical up to the extra untouched suffix,
including the exact halting step. See paired, all, lockstep and reached
in [T19Paired.lean](../../../../lean/Decidability/M4N2/Gliders/T19M7/Control/T19Paired.lean). This includes arbitrary initial
A, B, C and D configurations.

## The word calculation

Use [J and the blank budget](T19Live.md). The main lemma split of
[T19Fence.lean](../../../../lean/Decidability/M4N2/Gliders/T19M7/Control/T19Fence.lean) says that at least one of the following
holds on every finite w.

* J(w) has a certified stop.
* J(w1) has a certified stop.
* There is a word y of length |w|+2 with J(wt) = yt for every t.

The proof inducts on length. In the odd rule, if a subcall needs a
choice of suffix to force a stop, that choice propagates out. Otherwise
each subcall returns locally, adding two bits and preserving the
suffix. Even the last of the repeated arguments is shorter than w.

If J(w) returns y, put i = |y|−|w|−2. For k < i, J(w 0^k 1) has a
certified stop. For k ≥ i its result is y 0^(k−i) 1. If J(w) has no
finite evaluation, every such one-bit extension has a certified stop.
In all cases simultaneous **word returns** on w and w 0^k 1 are
decided by Space.probe w k. The word test distinguishes ordinary
results from stops, so keep it separate from physical halting.

## From the scan to the transition table

The executable check consumes the left side in modes A, C and D.
When an A on 1 starts a scan, a residual 1 0^k 1 w needs only the
finite calculation Space.probe w 0. Simultaneous halting requires
the scan to return on both inputs. By the word lemma, whenever that
is possible, the two returns share their entire output prefix.
An initial B or D gets an explicit entry rule. The exceptional case
D on 0 with empty strict right side can be decided outright. After
3 and 7 steps the two starts reach A on the same left stack with
right words 11 and 111. They cannot both halt.

The proof of lockstep checks that a configuration passing the test
cannot next take a right step beyond the explicit edge. Inductively
every suffix survives untouched. Conversely, if the unextended
computation halts without such a step, every extension does too.

## A necessary feature of any universal encoding

Suppose the run on t halts. Let i be the number of fresh cells visited
beyond its initial right edge. For every k ≥ 0,

    T19 halts on t·0^k 1    iff    k ≥ i.

Beyond that cutoff any finite suffix is harmless. Run check on t with
k additional explicit zero cells to decide the conjunction of halting
on t and on t·0^k 1. Explicit zeros preserve the actual halting time.
See margin, cutoff and reached.

Consequently any computable reduction of an undecidable problem to
T19 halting must, for **every** computable bound b on the encoded
instances, have a yes instance on which **all** isolated ones at
distances 0 through b prevent halting. Otherwise check at b decides
the source problem (tolerant). This leaves general universality open.
The [queue family](T19FIFO.md) already returns inside the supplied
word (Fence.no_extra). For the sister machine [M7](T19Sister.md),
every halting run tolerates all right extensions automatically.
