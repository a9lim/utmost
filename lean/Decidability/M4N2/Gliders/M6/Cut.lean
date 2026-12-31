import Decidability.M4N2.Gliders.M6.Drift
import Decidability.M4N2.CDScan.Shape

/-!
# Detecting entry into M6's two-parameter drift

Count blocks of four zeros before the first 1110, then blocks
of 1010 before the second. Beyond the first block of zeros the
total block count must be even. Test the final positive even
run of ones followed by 01. There is no suffix test.
-/

namespace Decidability.M4N2.Gliders.M6

open Decidability.M4N2.CDScan Variant Utmost

def evenEnd : Word → Bool
  | 1 :: 1 :: 0 :: 1 :: _ => true
  | 1 :: 1 :: x => evenEnd x
  | _ => false

def readTrain : Word → Option Nat
  | 1 :: 1 :: 1 :: 0 :: x => if evenEnd x then some 0 else none
  | 1 :: 0 :: 1 :: 0 :: x => (readTrain x).map Nat.succ
  | _ => none

def readFront : Word → Option Nat
  | 1 :: 1 :: 1 :: 0 :: x => readTrain x
  | 0 :: 0 :: 0 :: 0 :: x => (readFront x).map Nat.succ
  | _ => none

def glide : Test
  | 0 :: 0 :: 0 :: 0 :: w =>
    match readFront w with
    | some k => k % 2 == 0
    | none => false
  | _ => false

theorem end_ok (w) : evenEnd w = true ↔ ∃ n x, w = tail n x := by
  constructor
  · intro h
    induction w using evenEnd.induct with
    | case1 => exact ⟨0,_,rfl⟩
    | case2 x p ih =>
      rw [evenEnd] at h
      · obtain ⟨n,x,rfl⟩ := ih h
        exact ⟨n+1,x,rfl⟩
      · exact p
    | case3 => rw [evenEnd] at h <;> first | assumption | contradiction
  · rintro ⟨n,x,rfl⟩
    induction n with
    | zero => rfl
    | succ n ih => exact ih

theorem train_ok {w k} (h : readTrain w = some k) :
    ∃ n x, w = body (2*k) n x := by
  induction w using readTrain.induct generalizing k with
  | case1 x =>
    rw [readTrain] at h
    split at h
    · rename_i e
      cases h
      obtain ⟨n,x,rfl⟩ := (end_ok _).mp e
      exact ⟨n,x,rfl⟩
    · contradiction
  | case2 _ p => rw [readTrain, if_neg p] at h; contradiction
  | case3 x ih =>
    rw [readTrain] at h
    cases e : readTrain x with
    | none => rw [e] at h; contradiction
    | some j =>
      rw [e] at h
      cases h
      obtain ⟨n,x,rfl⟩ := ih e
      exact ⟨n,x,rfl⟩
  | case4 => rw [readTrain] at h <;> first | assumption | contradiction

theorem front_ok {w k} (h : readFront w = some k) :
    ∃ r a n x, P (P w) = front r a n x ∧ a+r = k := by
  induction w using readFront.induct generalizing k with
  | case1 x =>
    obtain ⟨n,x,rfl⟩ := train_ok (w := x) h
    exact ⟨0,k,n,x,rfl,rfl⟩
  | case2 w ih =>
    rw [readFront] at h
    cases e : readFront w with
    | none => rw [e] at h; contradiction
    | some j =>
      rw [e] at h
      cases h
      obtain ⟨r,a,n,x,p,rfl⟩ := ih e
      exact ⟨r+1,a,n,x,congrArg (fun z => P (P z)) p,rfl⟩
  | case3 => rw [readFront] at h <;> first | assumption | contradiction

theorem read_body (a n x) : readTrain (body (2*a) n x) = some a := by
  induction a with
  | zero =>
    change (if evenEnd (tail n x) then some 0 else none) = some 0
    rw [(end_ok _).mpr ⟨_,_,rfl⟩]
    rfl
  | succ a ih =>
    change (readTrain (body (2*a) n x)).map Nat.succ = some (a+1)
    rw [ih]
    rfl

theorem read_front (r a n x) :
    readFront (zeros (4*r) (A (body (2*a) n x))) = some (a+r) := by
  induction r with
  | zero => exact read_body a n x
  | succ r ih =>
    change (readFront (zeros (4*r) (A (body (2*a) n x)))).map Nat.succ = some (a+r+1)
    rw [ih]
    rfl

theorem glide_iff (w) :
    glide w = true ↔ ∃ r a n x b, w = front r a n x ∧ a+r = b+b := by
  constructor
  · intro h
    unfold glide at h
    split at h
    · split at h
      · rename_i k e
        obtain ⟨r,a,n,x,p,q⟩ := front_ok e
        have f := beq_iff_eq.mp h
        exact ⟨r,a,n,x,k/2,p,by omega⟩
      · contradiction
    · contradiction
  · rintro ⟨r,a,n,x,b,rfl,h⟩
    change (match readFront (zeros (4*r) (A (body (2*a) n x))) with
      | some k => k % 2 == 0
      | none => false) = true
    rw [read_front]
    exact beq_iff_eq.mpr (by omega)

theorem sound : Sound clear glide := by
  intro w h
  obtain ⟨r,a,n,x,b,rfl,p⟩ := (glide_iff w).mp h
  exact basin r a n x b p

abbrev Termination := OnFrames clear glide

def decider (h : Termination) := decideWith ((frames_iff (by decide : clear ≠ plain) _).mp h)

theorem decided_of_termination (h : Termination) :
    MachineDecidedBy (TM.ofCode 4 2 254484561) (decider h) :=
  decidedM6 _ sound

end Decidability.M4N2.Gliders.M6
