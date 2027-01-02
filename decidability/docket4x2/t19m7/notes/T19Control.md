# What can the two-rule evaluator program?

[Overview](../README.md) · Run commands from [checks](../checks/).

[Arbitrary finite control](T19Timer.md) removes the state-count bound
with a different representation and implements layered branching programs.

[Repeated reading and an unbounded counter](T19Counter.md) gives a
nonregular family for both T19 halting and J returns.
[Subroutines called on zero](T19Handlers.md) give the extension to
nested calls and a one-counter algorithm for that whole subfamily.

For T19, `1LA0RB_1LC1RA_0LD---_0RA0LC`, we can compile **any Boolean
formula into its halting problem**. The formula determines a bit template.
Each position is fixed or copies one input variable. Variable positions occur
in adjacent identical pairs on the right, or singly in the alternative left
layout below. There is no computation on the assignment in
preparing the tape beyond copying those bits.

Use state A and the finite tape

    ... 000 1110 [1] W(a) x 000 ...

where brackets mark the head. For every assignment a of the variables,
and every finite suffix x, T19 halts iff the formula is true. When it is
false, T19 escapes forever to the left. The machine is fixed throughout.
[`Formula.machine`](../../../../lean/Decidability/M4N2/Gliders/T19M7/Control/T19Formula.lean) proves the equivalence in Lean for
machine code 3854597411. In Lean the four cells to the left of the head
are stored nearest first, as [0,1,1,1].

A second layout puts a program to the left of the head, keeping *all*
of the right tape fixed. [Stored programs](T19Replay.md) goes further.
T19 can write a list of instructions, cover a bit with arbitrarily many
records, then retrieve it with a fixed reader.

The formula layout is a finite program that can require many copies of
each input bit.
There is an exact finite-state interpreter for the compiled part of the
calculus. The general evaluator also has data-controlled recursion. Whether
it can simulate arbitrary computations is open. See
[the two rules](T19Power.md) and [the exact halting reduction](T19Live.md).
A computable upper bound for extra blanks on successful calls would
decide the whole machine.

[Testing a counter](T19Balance.md) adds an internal zero test and
exact balance at the end of execution.

[Table lookup](T19Lookup.md) implements a binary table of arbitrary
size with a unary query.

[A queue of executable instructions](T19FIFO.md) gives a mode switch
and explains why this family still has a one-counter decision procedure.

## A conditional with a single control bit

Use ordinary bits and the auxiliary call J defined by H(11w) = 11 J(w).
A stop in this recursion certifies settled behavior. It is different from
a halting transition of the Turing machine.

Set S(b,z) = 100 b 0100010101 z and G(b,z) = 1 J(S(b,z)). Then

    G(0,z) = 111000010001010 11 z
    G(1,z) = 11100001000101101 z.

Every further J on the first answer inserts another 11 before z. On the
second answer a finite evaluation of J requires evaluating J(z), and
a stop in J(z) propagates outward. Extra processing of a live result is
described by the exact identity `Gate.inside`. In particular z may itself
be a program.

With the additional prefix 1001, J(1001 S(b,z)) = 1 J(G(b,z)). Concatenate
the 18-bit guards 1001100 b 0100010101 for a list of bits, followed by
a final 1. The computation returns a word if any control bit is zero and
stops iff all are ones. The first zero skips the entire remaining input.
See [T19Gate.lean](../../../../lean/Decidability/M4N2/Gliders/T19M7/Words/T19Gate.lean), especially `skip_all`, `required_bit`,
`skip_suffix`, `and_stop` and `and_result`.

## Seven prefixes, arbitrary control on six

Write instruction strings **in execution order**. In the following scripts
T means call J, 0 means prepend a one. In difference coordinates they mean
call T and prepend a zero, respectively. Define two macros

    C = T0
    D = 00TT0T0TT000TT0T0.

Each takes every Rᵢ x to Rⱼ g x for the indicated j, with extra bits g
depending only on the macro and i. The suffix x is arbitrary. The first six
bits of the result distinguish all seven states.

| i | Ordinary Rᵢ | Difference prefix Qᵢ | C | D |
|---|---|---|---|---|
| 0 | 111110000100010101 | 000001000110011111 | 1 | 6 |
| 1 | 1100001000100 | 0010001100110 | 2 | 1 |
| 2 | 1000010001000100 | 0100011001100110 | 3 | 2 |
| 3 | 111000010001000101 | 000100011001100111 | 4 | 3 |
| 4 | 111100001000100 | 000010001100110 | 5 | 4 |
| 5 | 100000010001000100 | 010000011001100110 | 6 | 5 |
| 6 | 11100100010001000 | 00010110011001100 | 0 | 2 |

Qᵢ consists of adjacent differences inside 1Rᵢ, excluding the comparison
of its final bit with the suffix. The prefix evaluator in
[T19Control.lean](../../../../lean/Decidability/M4N2/Gliders/T19M7/Control/T19Control.lean) refuses any call that could need a bit
of the unknown suffix. Its soundness proof certifies the table for all x.

Restrict to starting and ending states 0 through 5, with state 6 available
during execution. Words in C,D implement every transposition (0 i).
Also DD changes 0 to 2 and fixes the other five states. Thus all swaps and
all individual replacements are available. `Control.all_maps` gives a
constructive induction on the domain of a desired map. Breadth-first
search finds all 46,656 maps including 720 permutations, using at most 68
macros per map. The proof uses explicit witnesses and requires no search.

Encode an instruction string p by reversing it and replacing T by 11 and
0 by 0. Call this wire(p). For each f and its script p, the single input

    1 wire(C^6) wire(p) wire(0 C^6) 01 Rᵢ x

yields R_f(i) gᵢ x under one J. The enclosing J supplies the initial and
final instructions to complete C⁷ p C⁷. The two C⁷ act as identities on
the phase label. They still insert bits. See `Control.one_input`.

## Boolean formulas with a fixed input layout

Use the first five states. Replace one instruction of D by a variable
branch, with X₀ = 00 and X₁ = T. The following program in execution order
has the two indicated actions.

    D C^4   00TT0T0 X_b T000TT0T0   C^2 D   C^6 D C D C^5 D C^2 D C^6

    b = 0       identity
    b = 1       a = (4,0,3,1,2)   in image-list notation

The two encodings have width 253 and differ in one adjacent pair, 00
versus 11. The second action is the cycle 0 → 4 → 2 → 3 → 1 → 0.
The ten cases are checked by `Formula.choices` using the prefix evaluator.

Represent a Boolean result by identity or a. All permutations below are
given as lists of images of 0,1,2,3,4. The fixed involutions are

    F = (0,4,3,2,1)     K = (0,2,1,4,3)     L = (1,0,3,2,4).

For a program P with this specification, P⁻¹ is implemented by F P F.
Negation is P⁻¹ a. The following commutator implements conjunction of P,Q.

    L  P  K Q K  P⁻¹  K Q⁻¹ K  L

If either operand is identity the intervening factors cancel. If both
are a, direct multiplication gives a. This proves correctness by induction
without needing an assignment at compile time. Negation preserves the
number of variable reads, and conjunction costs twice the sum of the
two children's reads. A depth d formula has at most 4^d reads and an
O(4^d) bit template, polynomial in the number of leaves for balanced
formulas of logarithmic depth. Each read is two adjacent copies of the
variable. This is the five-state branching-program construction specialized
to the explicit T19 operations.

Starting at R₂, the second result bit of J is the truth value, since
R₂ starts with 10 and R₃ with 11. Prefixing the input by 11 makes this
the **fourth** result bit of the original crossing H. See
`Formula.one_call`, `Formula.output` and `Formula.crossing`.

To turn the truth value into actual halting, use R₀ instead. The fixed
left marker above performs the crossing and leaves three ones for a final
test. From A with these three ones and 11 R₄ y on the right, T19 halts in
17 steps. With 11 R₀ y it returns in A to the next marker with R₁ as the
new prefix, then escapes to the left. The arbitrary word y includes all
the inserted bits and x. See `device`, `reject`, `accept` and `machine`.

## Direct instructions on the left tape

On the right use 11w. In state A the symbols on the left, **including**
the current cell and reading outwards, are already an instruction stream.
A zero writes a one and moves left, so the new right tape is 11(1w).
The pair 10 gives a crossing H and therefore changes the right tape to
11 J(w) on success. `Formula.placement` proves this for any successful
instruction sequence.

Call the head-outward encoding σ, with σ(0) = 0 and σ(T) = 10. In
particular each choice of 00 versus T for an input variable is a literal
bit followed by a fixed zero. In tape order the alternative layout is

    ... 000 111 reverse(σ(p)) 00 [1] 11 R₆ x 000 ...

where p is the unwrapped instruction string, the same in both layouts.
The 100 starting at the head and read leftwards performs C, taking state
6 to 0. Every assignment now changes just **one cell per variable read**.
The front and right of the machine are independent of the formula.
See `Formula.left_machine`. Each variable can still be read many times.

## Streaming any six-state automaton

[T19Automata.lean](../../../../lean/Decidability/M4N2/Gliders/T19M7/Control/T19Automata.lean) proves that a single fixed block
size and a single encoding of all functions on six states work for every
alphabet and every word length. With the preceding left layout, use

1. a block setting the initial state,
2. one block for each input symbol in order, encoding its transition, and
3. a block sending accepting states to 4 and all others to 0.

The same three ones on the far left now turn the result into actual
halting. The initial state, transitions and acceptance set may be chosen
arbitrarily. For each fixed automaton this is a letter-by-letter
substitution with fixed end pieces, independent of the input length.
`Automata.interpreter` proves the halting equivalence and
`Automata.program_size` counts exactly (length + 2) times the block size.

To obtain equal widths, C⁷ and C³ D C² D C² D C² D C⁶ are identity programs
with widths 21 and 145. For any gap d at least 2900, choose b = 10d mod 21.
Then d − 145b is nonnegative and divisible by 21. So a finite set of scripts
can be padded to a common width. This is the existence proof.

Separately, [uniform.py](../checks/uniform.py) finds **704 bits** as the smallest
common width when using just C and D. The search tracks the shortest
paths to each six-tuple of labels in 0 through 6, for each residue mod 21.
Every path can be padded by C⁷. The first width for which every desired
tuple has a path in that residue is therefore optimal for this macro
alphabet. The script replays every one of the 46,656 witnesses and tests
a sample automaton computing a binary number modulo six directly on T19.
The numerical minimum is a search result. The Lean proof does not depend
on it.

## What remains missing

Any composition of C,D on these prefixes factors through the seven labels
as far as the visible control state is concerned. Each macro leaves old
bits behind the new state, and further such macros never inspect them.
The formula construction shares this limitation at its instruction
boundaries. It supplies all repeated reads on the initial tape. This
part can be arbitrarily complex as a finite Boolean expression and still
be entirely compatible with a decidable halting problem. The [readback calculation](T19Replay.md) shows that *other* programs
can indeed recover information at arbitrary depth. It still leaves open
whether the machine can maintain unbounded reusable memory and generate
its own next instruction stream from a finite start.

## Reproduce

The main results `Control.one_input`,
`Formula.crossing`, `Formula.machine`, `Formula.left_machine` and
`Automata.interpreter` depend only on propext and Quot.sound.

    bash check-lean.sh
    python3 check_control.py
    python3 formula.py
    python3 formula.py 'x & ~y' x=1 y=0 --tape
    python3 formula.py 'x & ~y' x=1 y=0 --left --tape
    python3 uniform.py
    python3 check_replay.py

[check_control.py](../checks/check_control.py) verifies the two tables in both
coordinates, every synthesized map, and example calls of J.
[formula.py](../checks/formula.py) builds the template and simulates the eight
transitions of T19 directly. The default tests try all assignments of
five formulas on both sides, with and without a suffix. The current unoptimized
compiler uses 318 tape cells for a variable and 6,051 for x AND y.
The left layout saves 40 cells. The simulator recognizes a false result when A has only blanks at and to the left
of its head. A simulation fuel limit raises an error if exceeded.
