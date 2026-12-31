import Decidability.M4N2.Heavy.H29.Budget
import Decidability.M4N2.Heavy.H29.Tape

/-!
# Deciding #29 on arbitrary finite tapes

Each return to a blank left half either settles the machine or
starts another scan. Pay for those restarts with a budget of seven
per decrease in the number of adjacent 11s. Away from this frontier
use induction on the length of the unexamined left half.
-/

namespace Decidability.M4N2.Heavy.H29

open Utmost Phase Out

def Ready (n : Nat) (w : Word) : Prop :=
  ∀ ⦃q x⦄, Clean (w ++ [O]) q x → Budget n q x

theorem ready (w) : Ready 7 w := fun ⦃_ _⦄ p => p.budget

/-- The allowance of seven is sharp. The clean restarts on
10001000010 are D B D D B D D in that order. -/
example : ¬ Ready 6 [I, O, O, O, I, O, O, O, O, I, O] := by
  intro h
  have p := h (.k (.sb (.k (.sd .base)) (.sd .base)))
  have p := p (.k (.sd .base))
  have p := p (.sd .base)
  have p := p (.k (.k (.k .base)))
  have p := p (.k (.sd (.sd (.sd (.k (.sb (.k .base) (.sd .base)))))))
  have p := p (.sd .base)
  have p := p (.k (.k (.k .base)))
  change d = a at p
  cases p

theorem Ready.pay {n w q x} (h : Ready n w) (g : Scan w (ret q x)) :
    ∃ m, Budget m q (x ++ [O]) ∧ 8 * pairs x + m ≤ 8 * pairs w + n := by
  obtain ⟨le, f⟩ := g.cert
  rcases Nat.eq_or_lt_of_le le with e | lt
  · exact ⟨n, h (f e), by rw [e]; exact Nat.le_refl _⟩
  · refine ⟨8, ?_, by omega⟩
    cases q with
    | a => trivial
    | b | d => intro r y p; exact p.budget

theorem frontierAux {n w} (h : Ready n w) : Settles (start [] w) := by
  generalize he : 8 * pairs w + n = k
  induction k using Nat.strongRecOn generalizing n w with
  | _ k prev =>
    obtain ⟨u, g⟩ := scans w
    cases u with
    | stop => exact g.sound []
    | ret q x =>
      refine Rank.reaches_of_reaches (g.sound []) ?_
      obtain ⟨m, bgt, le⟩ := h.pay g
      match m with
      | 0 =>
        change q = a at bgt
        subst q
        exact ⟨1, rfl⟩
      | m+1 =>
        cases q with
        | a => exact ⟨1, rfl⟩
        | b =>
          have lt : 8 * pairs (L x) + m < k := by rw [pairs_L]; omega
          exact prev _ lt (n := m) (w := L x) bgt rfl
        | d =>
          have lt : 8 * pairs (K x) + m < k := by rw [pairs_K]; omega
          exact Rank.reaches_of_reaches ⟨1, rfl⟩ (prev _ lt (n := m) (w := K x) bgt rfl)

theorem frontier (w) : Settles (start [] w) := frontierAux (ready w)

structure Left (l : Word) : Prop where
  a : ∀ w, Settles (exit sA l w)
  b : ∀ w, Settles (exit sB l w)
  d : ∀ w, Settles (exit sD l w)

theorem leftNil : Left [] :=
  ⟨fun _ => ⟨1, rfl⟩, frontier,
    fun w => Rank.reaches_of_reaches ⟨1, rfl⟩ (frontier (I :: w))⟩

theorem Left.finish {l} (h : Left l) (w) : Settles (start l w) := by
  obtain ⟨u, p⟩ := scans w
  cases u with
  | stop => exact p.sound l
  | ret q x =>
    refine Rank.reaches_of_reaches (p.sound l) ?_
    cases q with
    | a => exact h.a _
    | b => exact h.b _
    | d => exact h.d _

theorem left (l) : Left l := by
  induction l with
  | nil => exact leftNil
  | cons i l ih =>
    rcases bit i with rfl | rfl
    · exact ⟨fun _ => ⟨1, rfl⟩, ih.finish,
        fun r => Rank.reaches_of_reaches ⟨1, by cases l <;> rfl⟩ (ih.b (I :: r))⟩
    · exact ⟨fun r => Rank.reaches_of_reaches ⟨1, by cases l <;> rfl⟩ (ih.b (L r)),
        fun r => Rank.reaches_of_reaches ⟨1, by cases l <;> rfl⟩ (ih.d (L r)),
        fun r => Rank.reaches_of_reaches ⟨1, by cases l <;> rfl⟩ (ih.a (L r))⟩

theorem settles (s) : Settles s := by
  match s with
  | .halted _ => exact ⟨0, rfl⟩
  | .running q ⟨l, i, r⟩ =>
    have cases4 : ∀ q : Fin 4, q = sA ∨ q = sB ∨ q = sC ∨ q = sD := by decide
    rcases cases4 q with rfl | rfl | rfl | rfl
    · exact (left (i :: l)).a r
    · exact (left (i :: l)).b r
    · match r with
      | [] =>
        exact Rank.reaches_of_reaches ⟨1, by rcases bit i with rfl | rfl <;> rfl⟩
          ((left (L (i :: l))).b [])
      | j :: r =>
        exact Rank.reaches_of_reaches ⟨1, by rcases bit i with rfl | rfl <;> rfl⟩
          ((left (j :: i :: l)).b r)
    · exact (left (i :: l)).d r

def decider : Fin 4 → Tape 2 → Bool := Rank.decideOfReaches closed table settles

theorem decided : MachineDecidedBy (TM.ofCode 4 2 69940772) decider := by
  rw [← code_eq, TM.ofCode_code]
  exact machineDecidedBy_of_reaches closed_check settles

end Decidability.M4N2.Heavy.H29
