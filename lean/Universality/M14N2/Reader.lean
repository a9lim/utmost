import Universality.M14N2.Machine
import Universality.M2N14.Register

/-!
# The program reader of the (14, 2) machine

`UTMs/Binary14/Program.lean` of `haskallcurry/UTMs`, without the count of
`D`-reads-`0` events.

The program is a row of pairs `1 b`, one for each bit `b` of a register, then
a single `0`, the delimiter. From the delimiter `L` and `M` walk left over the
pairs (`return_pairs`, `enter_program`), turn at the blank left of them and
leave one more pair `1 0` there, and `U`, `V`, `W`, `X` come back writing the
prefix XOR of the bits (`read_pairs`): `U` and `V` carry a `0`, `W` and `X` a
`1`. The carry at the delimiter is the command: `U` goes on as `A`, `W` as
`D` (`read_command`).

So one visit is `M2N14.pxorAux false` on the register and `M2N14.outAux false`
is the command. For the register `M2N14.enc d (b :: bs)` of a string of
`2 ^ d` commands, `M2N14.enc_step` says the command is `b` and the register
left behind is that of `bs ++ [b]`: `next_command`. The pairs added on the
left hold zeros, which change nothing.
-/

namespace Utmost

namespace M14N2

open List (replicate)
open M2N14 (enc pxorAux outAux enc_step enc_ne_nil)

/-- The register on the tape, left to right: each bit `b` as the pair
    `1 b`. -/
def pairs : List Bool → List Bool
  | [] => []
  | b :: xs => true :: b :: pairs xs

theorem pairs_append (u v : List Bool) : pairs (u ++ v) = pairs u ++ pairs v := by
  induction u with
  | nil => rfl
  | cons b u ih => simp [pairs, ih]

/-- The sweeping state with carry `c`, on the first cell of a pair. -/
def carry : Bool → Fin 14
  | false => qU
  | true => qW

/-- The state a command leaves the delimiter in: `A` appends, `D` deletes. -/
def command : Bool → Fin 14
  | false => qA
  | true => qD

/-- The sweep to the right over the pairs: each bit becomes the XOR of the
    bits up to it, and the state is the running XOR. -/
theorem read_pairs : ∀ (u : List Bool) (c : Bool) (l r : List Bool),
    Reaches machine (fwd (carry c) l (pairs u ++ r))
      (fwd (carry (outAux c u)) ((pairs (pxorAux c u)).reverse ++ l) r)
  | [], _, _, _ => Reaches.refl _ _
  | x :: u, c, l, r => by
    have ih := read_pairs u (c ^^ x) ((c ^^ x) :: true :: l) r
    simp only [pairs, pxorAux, outAux, List.reverse_cons, List.append_assoc, List.cons_append,
      List.nil_append] at ih ⊢
    cases c <;> cases x <;> (tm_step; tm_step; exact ih)

/-- The way back to the left over the pairs, which `L` and `M` leave as they
    are. -/
theorem return_pairs : ∀ (u l r : List Bool),
    Reaches machine (back qL ((pairs u).reverse ++ l) r) (back qL l (pairs u ++ r))
  | [], _, _ => Reaches.refl _ _
  | b :: u, l, r => by
    have ih := return_pairs u (b :: true :: l) r
    simp only [pairs, List.reverse_cons, List.append_assoc, List.cons_append,
      List.nil_append] at ih ⊢
    refine ih.trans ?_
    cases b <;> (tm_step; tm_step; exact Reaches.refl _ _)

/-- From the delimiter to the left end of the pairs. A last bit `0` makes a
    double zero with the delimiter: `M` writes a `1` on it, `Y` and `F` put
    the `0` back. -/
theorem enter_program (v : List Bool) (b : Bool) (l r : List Bool) :
    ReachesP (back qL (false :: ((pairs (v ++ [b])).reverse ++ l)) r)
      (back qL l (pairs (v ++ [b]) ++ false :: r)) := by
  have ret := return_pairs v l (true :: b :: false :: r)
  simp only [pairs_append, pairs, List.reverse_append, List.reverse_cons, List.reverse_nil,
    List.append_assoc, List.cons_append, List.nil_append]
  cases b
  · refine ReachesP.backL (by rfl) ?_
    tm_step; tm_step; tm_step; tm_step
    exact ret
  · refine ReachesP.backL (by rfl) ?_
    tm_step; tm_step
    exact ret

/-- What is left of the gap, nearest cell first: the delimiter, the pairs of
    `u`, and one blank written out. -/
def memory (u : List Bool) : List Bool := false :: ((pairs u).reverse ++ [false])

/-- One visit to the program: from the delimiter and back to it, in the
    state of the command, with the prefix XOR written and a pair `1 0` added
    on the left. -/
theorem read_command (v : List Bool) (b : Bool) (r : List Bool) :
    ReachesP (back qL (memory (v ++ [b])) r)
      (fwd (command (outAux false (v ++ [b]))) (memory (false :: pxorAux false (v ++ [b]))) r) := by
  refine (enter_program v b [false] r).trans_reaches ?_
  have turn : Reaches machine (back qL [false] (pairs (v ++ [b]) ++ false :: r))
      (fwd qU [false, true, false] (pairs (v ++ [b]) ++ false :: r)) := by
    tm_step; tm_step; tm_step; tm_step; tm_step
    exact Reaches.refl _ _
  refine turn.trans ((read_pairs (v ++ [b]) false [false, true, false] (false :: r)).trans ?_)
  simp only [memory, pairs, List.reverse_cons, List.append_assoc, List.cons_append,
    List.nil_append]
  generalize outAux false (v ++ [b]) = o
  cases o <;> (tm_step; exact Reaches.refl _ _)

/-! ## Zeros on the left -/

theorem pxorAux_zeros (t : Nat) (u : List Bool) :
    pxorAux false (replicate t false ++ u) = replicate t false ++ pxorAux false u := by
  induction t with
  | zero => rfl
  | succ t ih =>
    show false :: pxorAux false (replicate t false ++ u) = false :: (replicate t false ++ _)
    rw [ih]

theorem outAux_zeros (t : Nat) (u : List Bool) :
    outAux false (replicate t false ++ u) = outAux false u := by
  induction t with
  | zero => rfl
  | succ t ih => exact ih

theorem exists_snoc {α : Type} : ∀ (u : List α), u ≠ [] → ∃ v x, u = v ++ [x]
  | [], h => absurd rfl h
  | [a], _ => ⟨[], a, rfl⟩
  | a :: b :: u, _ => by
    obtain ⟨v, x, e⟩ := exists_snoc (b :: u) (by simp)
    exact ⟨a :: v, x, by rw [e]; rfl⟩

/-! ## The register of a command string -/

/-- What is left of the gap after `t` visits: the register for the command
    string `cmds`, of length `2 ^ d`, with `t` pairs of zeros to its left. -/
def store (d t : Nat) (cmds : List Bool) : List Bool := memory (replicate t false ++ enc d cmds)

/-- One visit reads the first command of the string and moves it to the
    back. -/
theorem next_command (d t : Nat) (b : Bool) (bs r : List Bool) (hw : (b :: bs).length = 2 ^ d) :
    ReachesP (back qL (store d t (b :: bs)) r)
      (fwd (command b) (store d (t + 1) (bs ++ [b])) r) := by
  obtain ⟨e1, e2⟩ := enc_step d b bs false hw
  rw [Bool.false_xor] at e1 e2
  obtain ⟨v, x, hv⟩ := exists_snoc (enc d (b :: bs)) (enc_ne_nil d _ hw)
  have h := read_command (replicate t false ++ v) x r
  rw [List.append_assoc, ← hv, pxorAux_zeros, outAux_zeros, e1, e2] at h
  rw [store, store, List.replicate_succ, List.cons_append]
  exact h

end M14N2

end Utmost
