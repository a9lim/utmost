import Universality.M4N5.Machine
import Universality.M2N14.Register

/-!
# The program reader of the (4, 5) machine

`UTMs/FourFive/Program.lean` of `haskallcurry/UTMs`.

The program is a row of high digits at the left end of the tape. From the
blank left of it `A` turns round into `C`, and `B` and `C` sweep right over
the digits: `B` carries a `0` and `C` a `1`, each digit becomes the XOR of
the carry and itself, written low, and that is the new carry (`read_digits`).
The state the sweep ends in is the command: `B` appends and `C` deletes. On
the way back `A` puts the digits in their high form again (`return_digits`).

So one visit is `M2N14.pxorAux true` on the digits and `M2N14.outAux true` is
the command: the prefix XOR of ais523's register, started with carry `1`
where the machine with 14 states starts it with carry `0`. The digits are
that register with a piece cut off (`cut`). A register that is not all zeros
is some zeros, a `1`, and the rest; a sweep with carry `0` leaves the zeros
and the `1` as they are and comes to the rest with carry `1` (`cut_sweep`).
The tape holds the rest only. A string of commands that begins with a delete
has a register that puts out a `1`, so it is not all zeros (`can_read`), and
it stays so (`register_step`).

`next_command` is one visit for the register of a command string: it reads
the first command of the string and moves it to the back.
-/

namespace Utmost

namespace M4N5

open Sym
open M2N14 (enc pxorAux outAux enc_step)

/-! ## Cutting the register -/

/-- A register without its zeros on the left and without the `1` after them;
    `none` if it is all zeros. -/
def cut : List Bool → Option (List Bool)
  | [] => none
  | false :: u => cut u
  | true :: u => some u

/-- A sweep with carry `0` over a register is a sweep with carry `1` over
    what `cut` leaves of it. -/
theorem cut_sweep : ∀ {u x : List Bool}, cut u = some x →
    cut (pxorAux false u) = some (pxorAux true x) ∧ outAux false u = outAux true x
  | false :: u, _, h => cut_sweep (u := u) h
  | true :: _, _, h => by
    cases h
    exact ⟨rfl, rfl⟩

/-- A register of zeros puts out a `0`. -/
theorem out_of_cut_none : ∀ {u : List Bool}, cut u = none → outAux false u = false
  | [], _ => rfl
  | false :: u, h => out_of_cut_none (u := u) h

/-- The digits on the tape for the command string `p`, of length `2 ^ d`. -/
def register (d : Nat) (p : List Bool) : List Bool := (cut (enc d p)).getD []

/-- The register of a command string that begins with a delete is not all
    zeros. -/
theorem can_read {d : Nat} {u : List Bool} (h : (true :: u).length = 2 ^ d) :
    cut (enc d (true :: u)) ≠ none := by
  intro hn
  have ho := out_of_cut_none hn
  rw [(enc_step d true u false h).2] at ho
  exact absurd ho (by decide)

/-- One sweep with carry `1` over the digits for `b :: bs` leaves the digits
    for `bs ++ [b]` and puts out `b`. -/
theorem register_step {d : Nat} {b : Bool} {bs : List Bool} (h : (b :: bs).length = 2 ^ d)
    (ok : cut (enc d (b :: bs)) ≠ none) :
    cut (enc d (bs ++ [b])) ≠ none ∧
      pxorAux true (register d (b :: bs)) = register d (bs ++ [b]) ∧
      outAux true (register d (b :: bs)) = b := by
  obtain ⟨e1, e2⟩ := enc_step d b bs false h
  rw [Bool.false_xor] at e1 e2
  cases hx : cut (enc d (b :: bs)) with
  | none => exact absurd hx ok
  | some x =>
    obtain ⟨c1, c2⟩ := cut_sweep hx
    rw [e1] at c1
    rw [e2] at c2
    have hr : register d (b :: bs) = x := by
      rw [register, hx]
      rfl
    have hr' : register d (bs ++ [b]) = pxorAux true x := by
      rw [register, c1]
      rfl
    rw [hr, hr', c1]
    exact ⟨Option.some_ne_none _, rfl, c2.symm⟩

/-! ## The sweeps -/

/-- The sweeping state with carry `c`, and the state a command leaves the
    register in: `B` appends, `C` deletes. -/
def carry : Bool → Fin 4
  | false => qB
  | true => qC

/-- The sweep to the right over the digits: each becomes the XOR of the
    carry and the digits up to it, written low, and the state is the running
    XOR. -/
theorem read_digits : ∀ (u : List Bool) (c : Bool) (l r : List Sym),
    Reaches machine (fwd (carry c) l (u.map high ++ r))
      (fwd (carry (outAux c u)) (((pxorAux c u).map low).reverse ++ l) r)
  | [], _, _, _ => Reaches.refl _ _
  | x :: u, c, l, r => by
    have ih := read_digits u (c ^^ x) (low (c ^^ x) :: l) r
    simp only [pxorAux, outAux, List.map_cons, List.reverse_cons, List.append_assoc,
      List.cons_append, List.nil_append] at ih ⊢
    cases c <;> cases x <;> (tm_step; exact ih)

/-- The way back to the left over the digits, which `A` puts in their high
    form again. -/
theorem return_digits : ∀ (u : List Bool) (l r : List Sym),
    Reaches machine (back ((u.map low).reverse ++ l) r) (back l (u.map high ++ r))
  | [], _, _ => Reaches.refl _ _
  | x :: u, l, r => by
    have ih := return_digits u (low x :: l) r
    simp only [List.map_cons, List.reverse_cons, List.append_assoc, List.cons_append,
      List.nil_append] at ih ⊢
    refine ih.trans ?_
    tm_step
    exact Reaches.refl _ _

/-! ## The register of a command string -/

/-- The machine between two commands: in `A` on the blank left of the
    digits for the command string `p`, with `r` right of them. -/
def home (d : Nat) (p : List Bool) (r : List Sym) : Config 4 5 :=
  back [] ((register d p).map high ++ r)

/-- What a sweep leaves to its left, nearest cell first: the digits for `p`
    in their low form and the blank the turn has written. -/
def saved (d : Nat) (p : List Bool) : List Sym := ((register d p).map low).reverse ++ [.blank]

/-- One visit reads the first command of the string and moves it to the
    back. -/
theorem next_command {d : Nat} {b : Bool} {bs : List Bool} (h : (b :: bs).length = 2 ^ d)
    (ok : cut (enc d (b :: bs)) ≠ none) (r : List Sym) :
    ReachesP (home d (b :: bs) r) (fwd (carry b) (saved d (bs ++ [b])) r) := by
  obtain ⟨_, e1, e2⟩ := register_step h ok
  have hs := read_digits (register d (b :: bs)) true [.blank] r
  rw [e1, e2] at hs
  exact ReachesP.backNilR (by rfl) hs

/-- The way back from the gap to the blank left of the digits. -/
theorem restore (d : Nat) (p : List Bool) (r : List Sym) :
    Reaches machine (back (saved d p) r) (home d p r) :=
  return_digits (register d p) [.blank] r

end M4N5

end Utmost
