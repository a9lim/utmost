import Utmost.Cell
import Decidability.M4N2.Few2.F13.Blocks

/-!
# Reduction of #13 to restarts on blocks

An ordinary right cell can be crossed by a single terminating scan.
On a blank right half a return in B settles immediately. A return in D
can launch another scan, with 1010 prefixed to its result. It suffices
to rule out endless repetition when the count of adjacent ones stays
fixed, where the five rules of Pure apply.
-/

namespace Decidability.M4N2.Few2.F13

open Utmost Exit

/-- Only D returns restart. -/
inductive Finishes : Blocks → Prop where
  | intro : (∀ x, Pure w d x → Finishes (P (P x))) → Finishes w

def AllFinish : Prop := ∀ w, Finishes w

theorem closed (w) : Settles (B (z (p w)) []) := by
  have hwf := Mitm.wellFormed_of_check machineClosed_check
  obtain ⟨hl, _, hd, _⟩ := machineClosed.wellFormed_spec 2 hwf
  have h : ∀ i : Fin 8, machineClosed.nonhalt
      (machineClosed.dL (machineClosed.dL (machineClosed.dL i.val 0) 1) 0) 1 0 0 = true := by
    decide +kernel
  exact ⟨0, h ⟨_, machineClosed.classL_lt hl hd w⟩⟩

theorem turn {w q x} (s : Scan w q x) (r) :
    Reaches machine (D (p w) (z r))
      (match q with | b => B (z (p (p x))) r | d => D (p (p (p x))) r) := by
  cases q <;> exact Reaches.trans ⟨2, rfl⟩ ((s.sound (two r)).trans ⟨2, by cases r <;> rfl⟩)

theorem restart (all : AllFinish) (w) : Settles (D (p w) []) := by
  generalize he : pairs w = n
  induction n using Nat.strongRecOn generalizing w with
  | _ n prev =>
    have fin := all (blocks w)
    generalize hb : blocks w = v at fin
    induction fin generalizing w with
    | intro next ih =>
      rcases total w with t | ⟨q, x, s⟩
      · exact Rank.reaches_of_reaches ⟨2, rfl⟩ (t [I,I])
      cases q with
      | b => exact Rank.reaches_of_reaches (turn s []) (closed (p x))
      | d =>
        apply Rank.reaches_of_reaches (turn s [])
        have pair : pairs (p (p x)) = pairs x := by rw [pairs_p, pairs_p]
        rcases Nat.lt_or_eq_of_le s.count with lt | eq
        · exact prev _ (he ▸ lt) _ pair
        · have u := s.pure eq
          rw [hb] at u
          exact ih _ u _ (pair.trans (eq.trans he)) (by rw [blocks_p, blocks_p])

structure Right (r : Word) : Prop where
  b : ∀ w, Settles (B w r)
  d : ∀ w, Settles (D w r)

theorem Right.scan {r} (h : Right r) (w) : Settles (start w r) := by
  rcases total w with t | ⟨q, x, s⟩
  · exact t r
  cases q with
  | b => exact Rank.reaches_of_reaches (s.sound r) (h.b _)
  | d => exact Rank.reaches_of_reaches (s.sound r) (h.d _)

theorem zeroD (w r) (g : ∀ x, Settles (B (z (p x)) r))
    (h : ∀ x, Settles (D (p x) r)) : Settles (D w (z r)) := by
  match w with
  | [] => exact ⟨2, rfl⟩
  | a :: w =>
    rcases bit a with rfl | rfl
    · exact ⟨2, rfl⟩
    match w with
    | [] => exact ⟨6, rfl⟩
    | i :: w =>
      rcases bit i with rfl | rfl
      · rcases total w with t | ⟨q, x, s⟩
        · exact Rank.reaches_of_reaches ⟨2, rfl⟩ (t (two r))
        cases q with
        | b => exact Rank.reaches_of_reaches (turn s r) (g (p x))
        | d => exact Rank.reaches_of_reaches (turn s r) (h _)
      · exact Rank.reaches_of_reaches ⟨5, by cases r <;> rfl⟩ (h (I :: w))

theorem right (all : AllFinish) (r) : Right r := by
  induction r with
  | nil =>
    have hd : ∀ w, Settles (D w []) := fun w => zeroD w [] closed (restart all)
    refine ⟨?_, hd⟩
    intro w
    rcases total w with t | ⟨q, x, s⟩
    · exact t []
    cases q with
    | b => exact Rank.reaches_of_reaches (s.sound []) (closed x)
    | d => exact Rank.reaches_of_reaches (s.sound []) (hd _)
  | cons a r ih =>
    rcases bit a with rfl | rfl
    · exact ⟨ih.scan, fun w => zeroD w r (fun _ => ih.b _) (fun x => ih.d (p x))⟩
    · exact ⟨fun w => Rank.reaches_of_reaches ⟨1, by cases r <;> rfl⟩ (ih.d (I :: w)),
        fun w => Rank.reaches_of_reaches ⟨1, by cases r <;> rfl⟩ (ih.b (O :: w))⟩

theorem settles (all : AllFinish) (c) : Settles c := by
  match c with
  | .halted _ => exact ⟨0, rfl⟩
  | .running q ⟨l, a, r⟩ =>
    have cases4 : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
    rcases cases4 q with rfl | rfl | rfl | rfl
    · rcases bit a with rfl | rfl
      · exact ⟨1, rfl⟩
      · exact Rank.reaches_of_reaches ⟨1, by cases l <;> rfl⟩
          ((right all (l.headD O :: I :: r)).b l.tail)
    · exact (right all (a :: r)).b l
    · rcases bit a with rfl | rfl
      · exact Rank.reaches_of_reaches ⟨1, by cases l <;> rfl⟩
          ((right all (l.headD O :: I :: r)).d l.tail)
      · exact Rank.reaches_of_reaches ⟨1, by cases l <;> rfl⟩
          ((right all (l.headD O :: O :: r)).b l.tail)
    · exact (right all (a :: r)).d l

def decider (all : AllFinish) : Fin 4 → Tape 2 → Bool :=
  Rank.decideOfReaches machineClosed machine (settles all)

theorem decided_of_blocks (all : AllFinish) : MachineDecidedBy machine (decider all) :=
  machineDecidedBy_of_reaches machineClosed_check (settles all)

theorem code_eq : machine.code = 258390146 := by decide +kernel

theorem code_decided_of_blocks (all : AllFinish) :
    MachineDecidedBy (TM.ofCode 4 2 258390146) (decider all) := by
  rw [← code_eq, TM.ofCode_code]
  exact decided_of_blocks all

end Decidability.M4N2.Few2.F13
