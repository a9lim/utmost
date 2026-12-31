import Decidability.M4N2.Heavy.H21.Digits

/-!
# Consecutive visits to a Y prefix on #21

Every B output starts with Y or XXX. From XXX the only possible
continuation to another B uses three XX rules. This gives a first
return map on the part after a leading Y, with one or two real
jumps per round.
-/

namespace Decidability.M4N2.Heavy.H21

open Digit Tag

inductive Normal : Tag → Digits → Prop where
  | hit : Normal D (Y :: X :: s)
  | pass : Normal q u → Normal q (Y :: u)
  | emit : Normal D u → Normal B (xxx u)
  | twice : Normal B u → Normal D u
  | double : Normal D u → Normal B (Y :: Y :: u)

def Form (s : Digits) : Tag → Digits → Prop
  | B, u => Normal B u
  | D, u => Normal D u ∧ (Normal B s → Normal B (Y :: u))

theorem Read.form {s q u} (p : Read s q u) : Form s q u := by
  induction p with
  | hit => exact ⟨.hit, fun h => by cases h⟩
  | @pass _ q _ _ g =>
    cases q with
    | B => exact .pass g
    | D => exact ⟨.pass g.1, fun _ => .double g.1⟩
  | emit _ g => exact .emit g.1
  | twice _ _ _ h => exact ⟨.twice h, fun _ => .pass h⟩
  | again _ _ g h => exact h.2 g

theorem Normal.front {u} (h : Normal B u) :
    (∃ v, u = Y :: v) ∨ ∃ v, u = xxx v ∧ Normal D v := by
  cases h with
  | pass | double => exact .inl ⟨_,rfl⟩
  | emit p => exact .inr ⟨_,rfl,p⟩

theorem Normal.zero {u} (h : Normal D (X :: u)) : ∃ v, u = xx v := by
  cases h with
  | twice p => cases p; exact ⟨_,rfl⟩

theorem nextTriple {v z} (h : Normal D v) (p : Read (xxx v) B z) :
    ∃ t u, v = xxx t ∧ Read t B u ∧ z = Y :: Y :: Y :: u := by
  cases p with
  | pass p =>
    cases p with
    | pass p =>
      obtain ⟨_,rfl⟩ := h.zero
      cases p with
      | pass g => exact ⟨_,_,rfl,g,rfl⟩

inductive Round : Digits → Digits → Prop where
  | short : Read s B t → Read t D u → Round u s
  | long : Read s D (xxx t) → Read t B u → Round (Y :: Y :: u) s

theorem Round.jumps {s u} (p : Round u s) :
    Step (Y :: u) (Y :: s) ∨ ∃ v, Step v (Y :: s) ∧ Step (Y :: u) v := by
  cases p with
  | short a b => exact .inl (.again a b)
  | long a b => exact .inr ⟨_,.emit a,.pass (.pass (.pass b))⟩

theorem round_sound {s u} (p : Round u s) (w) :
    Utmost.Reaches table (start [] (enc (Y :: s) ++ w)) (start [] (enc (Y :: u) ++ w)) := by
  rcases p.jumps with q | ⟨_,a,b⟩
  · exact step_sound q w
  · exact (step_sound a w).trans (step_sound b w)

theorem roundAcc {s} (h : Acc Round s) : Acc Step (Y :: s) := by
  induction h with
  | intro s _ prev =>
    constructor
    intro x p
    cases p with
    | again a b => exact prev _ (.short a b)
    | emit a =>
      constructor
      intro z b
      obtain ⟨_,_,rfl,g,rfl⟩ := nextTriple a.form.1 b
      exact prev _ (.long a g)

def Remaining := ∀ s, Normal B (Y :: s) → Acc Round s

theorem all_steps (h : Remaining) (x) : Acc Step x := by
  constructor
  intro u p
  have n : Normal B u := Read.form p
  rcases n.front with ⟨_,rfl⟩ | ⟨_,rfl,g⟩
  · exact roundAcc (h _ n)
  · constructor
    intro z b
    have m : Normal B z := Read.form b
    obtain ⟨_,_,_,_,rfl⟩ := nextTriple g b
    exact roundAcc (h _ m)

theorem fromSteps {x} (h : Acc Step x) : ∀ s, x = Y :: s ∨ Step (Y :: s) x → Acc Round s := by
  induction h with
  | intro x _ ih =>
    intro s e
    rcases e with rfl | q
    case inr => exact ih _ q _ (.inl rfl)
    constructor
    intro u p
    rcases p.jumps with q | ⟨v,a,b⟩
    · exact ih _ q _ (.inl rfl)
    · exact ih _ a _ (.inr b)

theorem remaining_iff : Remaining ↔ Termination :=
  ⟨fun h => termination_iff.mpr (all_steps h),
    fun h _ _ => fromSteps (termination_iff.mp h _) _ (.inl rfl)⟩

def deciderOfRounds (h : Remaining) := decideWith (remaining_iff.mp h)

theorem decided_of_rounds (h : Remaining) :
    Utmost.MachineDecidedBy (Utmost.TM.ofCode 4 2 69977620) (deciderOfRounds h) :=
  decided_of_termination _

end Decidability.M4N2.Heavy.H21
