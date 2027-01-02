# A queue of executable instructions

[Overview](../README.md) · Run commands from [checks](../checks/).

T19 can write a list of instructions, execute the oldest one and place a
new instruction at the back. A stored instruction may also switch to a
mode where commands run immediately. One bit of state chooses which
effect an instruction has.

This particular program model **admits an exact one-counter summary**.
That upper bound is about the halting test for the construction below.
It says nothing about eliminating the queue from the actual physical
run or deciding the [general evaluator](T19Live.md).

## Try the machine

    python3 check_fifo.py +10 +0F .01 .01 .01
    python3 check_fifo.py +10 +0F .01 .01 .01 .00 +11
    python3 check_fifo.py +10 +0F .01 .01 .01 --tape

An instruction is a two-character string. Its first character gives the
result on bit 0, and the second on bit 1. Either result is 0, 1 or F.
Thus 01 leaves the bit alone, 10 flips it, 11 sets it to one, and 0F
asks for a mode change on one.

The examples start with bit 0 and one queued identity. In the first
example the machine writes the flip, then the conditional. The three
ticks apply the identity, the flip and the conditional, in that order.
The conditional takes the F branch. T19 halts after 128,962 steps.
In the second example the additional commands leave it in queue mode
and it escapes left after 151,728 steps.

## Exact semantics

There are nine choices of instruction f. The two commands are +f (add)
and .f (tick). The queue is nonempty, with a Boolean register.

* In queue mode +f appends f. A tick .f executes the oldest stored
  instruction on the register. If it gives a bit, update the register,
  remove that instruction and append f. If it gives F, discard the
  queue and enter immediate mode with value F.
* In immediate mode .f sets the value to f of the current bit,
  interpreting F as bit 1. In this mode +f does nothing on value F.
  On either ordinary bit, +f starts a fresh queue containing just f
  and retains that bit.
* After the last command, a fixed script makes T19 halt in immediate
  mode and escape to the left in queue mode.

The operands of the commands come from the initial tape. Executed queue
entries determine the register update and whether the mode changes.
They cannot select a new operand to append.

## How the tape works

Use the ordinary scripts of [the counter with a zero test](T19Balance.md).
D is the pass, Q writes the separator R on S, F is the flag. Each
instruction f has a record G(f) and a script P(f). A queue with oldest
entry a, then b, then newest c and register s has this form.

    S G(c) R G(b) R G(a) M(s) x

Any suffix x is allowed. The identity record is empty. Marker M(0)
is the counter's miss prefix after S, and M(1) its trap prefix after S.
The two commands in execution order are

    +f       Q P(f)
    .f       D P(f).

Starting with 11 before the stored word, these use the same head-outward
instruction stream as the previous examples. End with TT00T00000TT0T0,
then three ones. For full tape and single-J layouts see
[check_fifo.py](../checks/check_fifo.py), [T19FIFO.lean](../../../../lean/Decidability/M4N2/Gliders/T19M7/Control/T19FIFO.lean) and
[T19FIFOBlocks.lean](../../../../lean/Decidability/M4N2/Gliders/T19M7/Control/T19FIFOBlocks.lean).

The prefix certificates prove three useful properties. P(f) writes G(f)
on S while preserving all old data, and preserves F up to extra bits.
Scanning G(f) delegates to the rest of the scan, then executes P(f)
on the result. A pass at the oldest record updates M(s) or sets F
according to that record's instruction.

More explicitly, on a pass that produces a bit s′, the example queue
first becomes S R G(c) R G(b) M(s′) y. Finishing the tick with P(f)
produces S G(f) R G(c) R G(b) M(s′) y. The case of a one-entry queue
has no separator left after the pass. On a switch, the flag propagates
through every newer record instead. The extra suffix bits y are never
needed at a subsequent command boundary.

The theorem `simulation` gives the invariant for all command streams.
`reached` states it on the Turing machine with arbitrary further left
instructions. `machine` proves the halting test from arbitrary encoded
states. In `single` the same program in one J input always returns a
word of which bit five is 0 exactly in immediate mode (`fifth`).

## Why a single counter is enough to predict the result

Look ahead through the current queue once. If some entry would trigger
the first switch, keep just its distance in ticks, including the triggering
tick. Nothing enqueued meanwhile can execute before that switch, and
the switch discards all the remaining entries. Each tick decreases the
distance. Adds have no effect on the prediction.

Otherwise keep the queue length and the bit that all the currently queued
entries would leave. A new operand acts on this predicted bit. An add
increases the length, a tick leaves it fixed. If the new operand would
cause a switch, the updated length becomes its distance. Immediate mode
needs only three values. A return to queue mode starts a new prediction
with one entry.

Theorems `next_summary`, `one_counter` and `check_ok` prove these updates
exactly. The algorithm works in decoded execution order and takes linear
time in the initial queue and command stream. It provides no running-time
bound on arbitrary inputs to T19.

## Verification

    bash check-lean.sh
    python3 check_fifo.py

The second command checks all 378 pairs of an initial one-entry queue
or immediate value with an incoming command. It then tests 120 longer
command sequences with extra suffix data, checking every intermediate
encoded state and the summary. Twenty of these longer examples also run
the raw TM and the J recursion. The proofs use only propext and Quot.sound.
[states.py](../checks/states.py) is the exploration that found the instructions.
