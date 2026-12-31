import Decidability.M4N2.Gliders.T2.Rules

/-!
# Three infinite behaviours of T2

B can escape through the left blanks and D can advance through
right blanks with a 0 on its left. The longer right-moving cycle
is two K returns on an arbitrary suffix. The proof composes
successful scans, without unrolling intermediate Turing steps.
-/

namespace Decidability.M4N2.Gliders.T2

open Utmost Mode

theorem kFirst (w) : K (G w) (X (X (Y w))) := by
  have a : Eval p (Y w) (X (Y w)) := .p0 .z11
  have b : Eval m (X (Y w)) (X (Y w)) := .m101 a
  exact ⟨_, .f01 a b, .m101 (.p1 (.f01 a b))⟩

theorem kSecond (w) : K (X (X (Y w))) (G (Y (G w))) := by
  have a : Eval p (Y w) (X (Y w)) := .p0 .z11
  have b : Eval p (X (Y w)) (X (X (Y w))) := .p1 (.f01 a (.m101 a))
  exact ⟨_, .f1 (.f01 b (.m101 b)), .m11⟩

theorem period (w) : Reaches machine (base (G w)) (base (G (Y (G w)))) :=
  (kFirst w).reaches.trans (kSecond w).reaches

def glide : Word → Bool
  | 0 :: _ => true
  | 1 :: 0 :: 1 :: 0 :: 1 :: 1 :: 0 :: 1 :: 0 :: 1 :: 1 :: _ => true
  | _ => false

def perpetual (q : Fin 4) (t : Tape 2) : Bool :=
  t.head == O &&
    ((q == 1 && t.left.isEmpty && t.right.head? == some O) ||
     (q == 3 && t.right.isEmpty && glide t.left))

abbrev Settles (s) := Rank.Reaches machine (stopAt perpetual) s

theorem endless (f : Word → Config 4 2) (s : Word → Word)
    (start : ∀ a, (f a).isHalted = false)
    (next : ∀ a, ∃ n, 0 < n ∧ run machine n (f a) = f (s a)) (k : Nat) (a) :
    (run machine k (f a)).isHalted = false := by
  induction k generalizing a with
  | zero => exact start _
  | succ k ih =>
    obtain ⟨n, pos, step⟩ := next a
    have h := ih (s a)
    cases e : run machine (k+1) (f a) with
    | running => rfl
    | halted =>
      rw [← step, ← run_add, show n + k = k + 1 + (n-1) by omega, run_add, e, run_halted] at h
      contradiction

theorem period_pos (w) :
    ∃ n, 0 < n ∧ run machine n (base (G w)) = base (G (Y (G w))) := by
  obtain ⟨n, h⟩ := period w
  cases n with
  | zero =>
    exfalso
    change base _ = base _ at h
    have g := congrArg (fun c : Config 4 2 => match c with
      | .running _ t => t.left.length
      | _ => 0) h
    change w.length + 11 = w.length + 19 at g
    omega
  | succ n => exact ⟨_,Nat.succ_pos _,h⟩

theorem perpetual_sound (q t) (h : perpetual q t = true) : ¬ HaltsFrom machine q t := by
  obtain ⟨l,i,r⟩ := t
  simp only [perpetual, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    List.isEmpty_iff] at h
  obtain ⟨rfl,h⟩ := h
  rintro ⟨m, hm⟩
  apply Bool.false_ne_true
  refine Eq.trans (b := (run machine m (.running q ⟨l,O,r⟩)).isHalted) ?_ hm
  symm
  rcases h with ⟨⟨rfl,rfl⟩,h⟩ | ⟨⟨rfl,rfl⟩,h⟩
  · cases r with
    | nil => contradiction
    | cons j r =>
      have : j = O := Option.some.inj h
      subst j
      exact endless (fun w => B [] (O :: w)) (List.cons I)
        (fun _ => rfl) (fun _ => ⟨3,by decide,rfl⟩) m r
  unfold glide at h
  split at h
  · exact endless (fun x => D (O :: x) []) (List.cons I)
      (fun _ => rfl) (fun _ => ⟨3,by decide,rfl⟩) m _
  · exact endless (fun x => base (G x)) (fun x => Y (G x))
      (fun _ => rfl) period_pos m _
  · contradiction

end Decidability.M4N2.Gliders.T2
