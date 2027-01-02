# Calling a program on zero

[Overview](../README.md) · Run commands from [checks](../checks/).

The [counter](T19Counter.md) can do more than block on an unmatched
decrement. Put a finite list of subroutines on the right, and the main
program on the left. Each is an arbitrary finite string of + and −.

* A plus increments the counter.
* A minus at positive count decrements it.
* A minus at zero consumes the next subroutine, invokes it at counter
  value zero, then resumes the caller with the value the subroutine left.
  A subroutine may call the next one in the same way.
* A call when no subroutine remains prevents a halt. Finishing the main
  program causes a halt, even if subroutines are left unused.

For example, take main program −−− and subroutines −+ and ++. The first
minus invokes −+, whose own minus invokes ++. The inner return has count
two. The outer return has count three. The two remaining main decrements
leave one and T19 halts. Removing the second subroutine prevents a halt.
Try both encodings and run the actual machine.

    python3 check_handlers.py '---/-+/++' --tape
    python3 check_handlers.py '---/-+'

The slashes separate the main program and successive subroutines.
Brackets mark the initial head in physical tape order. The independent
transition check uses up to three million steps. The decision given
first by the backwards algorithm has no such limit.

[T19Handlers.lean](../../../../lean/Decidability/M4N2/Gliders/T19M7/Control/T19Handlers.lean) proves this for all programs and all
finite lists, both on T19 (`machine`) and in one J input (`single`).

## Encoding

Use the notation of [the counter](T19Counter.md). For a source program
q, let c(q) concatenate the increment and decrement scripts, and let K
be P₀ without its final T0. Define

    A(q) = 1 wire(c(q) K) 01 U
    V    = A(q₁) A(q₂) … A(qₙ) 1.

On the counter tape for the main program replace the final lone 1
immediately after S by V. This is the entire change. For the single-call
version use 1 wire(c(main)) 01 U V.

The general rule proved by `service` is useful outside the counter model.
For any instruction script p and suffix x, suppose p changes S x to S y.
For any row R, running the decrement script has this exact effect.

    S R 1 wire(p K) 01 U x    →    S G₁ G₂ R G₀ y

The two-rule compiler supplies the T0 missing from K. This makes the
subroutine execute on fresh header S and the part x beyond that
subroutine. Its result has the old records reinstated in front.
Conversely a successful return requires p to have run to completion.
If the count is positive, the first X in front of this code absorbs
the decrement as usual and the subroutine remains available for later.

## How strong is this feature?

The source program can nest calls to any finite depth. For these
counter programs the **halting question still takes only one natural
number of working storage** in a scan of the decoded instructions.
Read the main program backwards, starting with demand zero. A minus
increases demand by one. A plus decreases demand by one, clipped at zero.
This computes the least starting balance needed to avoid underflow.

At a program boundary, accept if demand is zero. Otherwise, if there
is a next subroutine, subtract one for the triggering decrement and
scan that subroutine backwards, continuing with the remaining demand.
If subroutines run out with positive demand, reject. This is linear
in the number of decoded instructions and subroutine boundaries. See
`criterion`, `one_pass` and the executable `check` with `check_ok`.
The argument applies to the counter and subroutine encoding alone.
The general problem for arbitrary bit strings is [still open](T19Live.md).

## Verification

Run the following commands.

    bash check-lean.sh
    python3 check_handlers.py

The second check compares the source execution, backwards demand
calculation, actual T19 transitions and J recursion on 799 examples
through six symbols including up to two separators. It also tests
longer call chains. The general theorems use only propext and Quot.sound.
