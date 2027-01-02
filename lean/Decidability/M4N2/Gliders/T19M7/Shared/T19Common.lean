import Decidability.M4N2.Gliders.T19M7.Words.T19Narrow
import Decidability.M4N2.Gliders.T19M7.Shared.T19Sister
import Decidability.M4N2.Gliders.T19M7.Shared.M7Single

/-!
# Common tests for the two choices of blank

M7 uses exactly a subfamily of the same words as T19, with the
same optional one after the first inner call. M7 always uses the
finite prefix operation and then begins its restart loop.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Common

open Utmost Sister
open Decidability.M4N2.CDScan (zeros ones)

variable {a i n : Nat} {w x y z u v : Word}

abbrev seed (a i : Nat) (x : Word) := Narrow.body a i (I :: O :: x)

theorem form (a i : Nat) (x : Word) :
    frame (seed a i x) = M7.single a i (Sister.flip x) := by
  rw [seed,Narrow.body,frame,flip_i]
  change zeros (2*a+2) (ones 4 (O :: Sister.flip (put O (2*i+1) (I :: O :: I :: I :: O :: x)))) = _
  rw [flip_o]
  rfl

theorem crossing (a i : Nat) (x : Word) :
    chunk 0 (seed a i x) = core a 1 (odd i (odd 0 (I :: O :: x))) := rfl

theorem eligible (x : Word) : OddTail (I :: O :: x) :=
  ⟨0,_,rfl,.inr ⟨x,rfl⟩⟩

def iterate : Nat → Word → Option Word
  | 0, w => some w
  | n+1, w => (Space.probe w 0).bind (iterate n)

theorem iterates (n : Nat) (w y : Word) :
    times n (frame w) y ↔ ∃ z, iterate n w = some z ∧ y = frame z := by
  induction n generalizing w with
  | zero =>
    constructor
    · intro p; cases p; exact ⟨_,rfl,rfl⟩
    · rintro ⟨z,e,rfl⟩
      cases e
      exact .refl
  | succ n ih =>
    constructor
    · intro p
      cases p with
      | more r s =>
        obtain ⟨u,h,rfl⟩ := (bridge _ _).mp r
        obtain ⟨v,g,rfl⟩ := (ih _).mp s
        exact ⟨_,by rw [iterate,h]; exact g,rfl⟩
    · rintro ⟨z,e,rfl⟩
      rw [iterate] at e
      cases h : Space.probe w 0 with
      | none => rw [h] at e; contradiction
      | some u =>
        rw [h] at e
        exact .more ((bridge _ _).mpr ⟨_,h,rfl⟩) ((ih _).mpr ⟨_,e,rfl⟩)

def move (w : Word) : Option Word :=
  if M7.glide (frame w) then none else next w

def finished : Nat → Word → Bool
  | 0, w => (move w).isNone
  | n+1, w => match move w with
    | none => true
    | some x => finished n x

def Finishes (w : Word) := ∃ n, finished n w = true

theorem moves (w y : Word) :
    M7.Step y (frame w) ↔ ∃ z, move w = some z ∧ y = frame z := by
  constructor
  · intro p
    obtain ⟨z,h,rfl⟩ := (loop _ _).mp p.2
    exact ⟨z,by rw [move,p.1]; exact (next_iff _ _).mpr ((loop _ _).mpr ⟨_,h,rfl⟩),rfl⟩
  · rintro ⟨z,h,rfl⟩
    rw [move] at h
    cases t : M7.glide (frame w) <;> rw [t] at h
    · exact ⟨t,(next_iff _ _).mp h⟩
    · contradiction

theorem finite_aux (h : Acc M7.Step y) (e : y = frame w) : Finishes w := by
  induction h generalizing w with
  | intro y _ ih =>
    cases e
    cases q : move w with
    | none => exact ⟨0,by rw [finished,q]; rfl⟩
    | some u =>
      obtain ⟨k,p⟩ := ih _ ((moves _ _).mpr ⟨u,q,rfl⟩) (w := u) rfl
      exact ⟨k+1,by rw [finished,q]; exact p⟩

theorem finite_iff (w : Word) : Finishes w ↔ Acc M7.Step (frame w) := by
  refine ⟨?_,fun h => finite_aux h rfl⟩
  rintro ⟨n,h⟩
  induction n generalizing w with
  | zero =>
    constructor
    intro y p
    obtain ⟨z,e,_⟩ := (moves _ _).mp p
    rw [finished,e] at h
    contradiction
  | succ n ih =>
    constructor
    intro y p
    obtain ⟨z,e,rfl⟩ := (moves _ _).mp p
    rw [finished,e] at h
    exact ih _ h

def NeedExtra (a i : Nat) : Prop :=
  (a = 0 ∧ i = 0) ∨ (a = 1 ∧ i = 0) ∨ (a = 1 ∧ i = 1)

def Tests : Prop :=
  ∀ a i x n,
    (∀ y, iterate n (seed a i x) = some y → Finishes y) ∧
    (NeedExtra a i → ∀ u, Space.probe (seed a i x) 0 = some u →
      ∀ y, iterate n (I :: u) = some y → Finishes y)

theorem direct (t : Tests) (a i : Nat) : M7.Only.Plain a i := by
  intro x n y h
  have f : frame (seed a i (Sister.flip x)) = M7.single a i x := by rw [form,flip_twice]
  rw [← f] at h
  obtain ⟨z,e,rfl⟩ := (iterates _ _ _).mp h
  exact (finite_iff z).mp ((t _ _ _ _).1 z e)

theorem extra (t : Tests) (d : NeedExtra a i) : M7.Only.Extra a i := by
  intro x u h n y g
  have f : frame (seed a i (Sister.flip x)) = M7.single a i x := by rw [form,flip_twice]
  rw [← f] at h
  obtain ⟨v,e,rfl⟩ := (bridge _ _).mp h
  change times n (frame (I :: v)) y at g
  obtain ⟨z,p,rfl⟩ := (iterates _ _ _).mp g
  exact (finite_iff z).mp ((t _ _ _ _).2 d v e z p)

theorem tests_iff : Tests ↔ M7.Termination := by
  constructor
  · intro t
    exact M7.Only.tests_iff.mp
      ⟨direct t,extra t (.inl ⟨rfl,rfl⟩),extra t (.inr (.inl ⟨rfl,rfl⟩)),
      extra t (.inr (.inr ⟨rfl,rfl⟩))⟩
  · intro d
    have q : ∀ w, Finishes w := fun w => (finite_iff _).mpr (M7.Only.all d _)
    exact fun _ _ _ _ => ⟨fun _ _ => q _,fun _ _ _ _ _ => q _⟩

theorem decided_of_common (t : Tests) : MachineDecidedBy M (M7.decider (tests_iff.mp t)) :=
  M7.decided_of_termination _

end Decidability.M4N2.Gliders.Scan.T19.Power.Common
