import Decidability.M4N2.Counters.T10.Carry

/-!
# Detecting infinite runs of T10

A runs off the left edge. B with an isolated top 1 shifts it
two cells at a time. At a wall the two counter families grow a
zero digit at every full carry, with no bound on its duration.
-/

namespace Decidability.M4N2.Counters.T10

open Utmost

def clock : Word → Bool
  | [0,1] | [1,0,1] => true
  | 0 :: 0 :: 0 :: w => clock w
  | _ => false

def marker : Word → Word → Bool
  | 0 :: _, w => w == [I]
  | 1 :: 1 :: _, w => clock w
  | _, _ => false

def perpetual (q : Fin 4) (t : Tape 2) : Bool :=
  (q == 0 && t.head == O && t.left.isEmpty) ||
  (q == 1 && marker t.left (t.head :: t.right))

abbrev Settles (s) := Rank.Reaches machine (stopAt perpetual) s

theorem endless {α : Type} (f : α → Config 4 2) (s : α → α)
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

def rightLen : Config 4 2 → Nat
  | .running _ t => t.right.length + 1
  | .halted _ => 0

theorem wallLen (k i w l) :
    rightLen (W (pad k (i :: w)) l) = 3*k + w.length + 1 := by
  have e := padLen k (i :: w)
  rw [List.length_cons, ← Nat.add_assoc] at e
  cases k <;> exact e

theorem positive (k i w l)
    (h : Reaches machine (W (pad k (i :: w)) l) (W (pad (k+1) (i :: w)) l)) :
    ∃ n, 0 < n ∧ run machine n (W (pad k (i :: w)) l) = W (pad (k+1) (i :: w)) l := by
  obtain ⟨n,g⟩ := h
  cases n with
  | zero =>
    change W _ _ = W _ _ at g
    have he := congrArg rightLen g
    exfalso
    rw [wallLen, wallLen] at he
    omega
  | succ n => exact ⟨_, Nat.succ_pos _, g⟩

theorem live01 (k l m) : (run machine m (W (pad k [O,I]) l)).isHalted = false :=
  endless (fun n => W (pad n [O,I]) l) Nat.succ (fun _ => rfl)
    (fun n => positive n _ _ _ (grow01 n l)) m k

theorem live101 (k l m) : (run machine m (W (pad k [I,O,I]) l)).isHalted = false := by
  cases k with
  | zero =>
    cases m with
    | zero => rfl
    | succ m => exact live01 0 (I :: l) m
  | succ k =>
    exact endless (fun n => W (pad (n+1) [I,O,I]) l) Nat.succ (fun _ => rfl)
      (fun n => positive (n+1) _ _ _ (grow101 n l)) m k

theorem clock_sound (w) (h : clock w = true) (l m k) :
    (run machine m (W (pad k w) l)).isHalted = false := by
  unfold clock at h
  split at h
  · exact live01 _ _ _
  · exact live101 _ _ _
  · rw [padZ]
    exact clock_sound _ h l m _
  · contradiction
termination_by w.length

theorem perpetual_sound (q t) (h : perpetual q t = true) : ¬ HaltsFrom machine q t := by
  obtain ⟨l,i,r⟩ := t
  simp only [perpetual, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    List.isEmpty_iff] at h
  rintro ⟨m, hm⟩
  apply Bool.false_ne_true
  refine Eq.trans (b := (run machine m (.running q ⟨l,i,r⟩)).isHalted) ?_ hm
  symm
  rcases h with ⟨⟨rfl,rfl⟩,rfl⟩ | ⟨rfl,h⟩
  · exact endless (fun w => A w []) (List.cons O) (fun _ => rfl)
      (fun _ => ⟨1, Nat.zero_lt_one, rfl⟩) m r
  unfold marker at h
  split at h
  · rename_i _ x
    obtain ⟨rfl,rfl⟩ := List.cons.inj (beq_iff_eq.mp h)
    exact endless (H [I]) P (fun _ => rfl)
      (fun _ => ⟨8, by decide, climbLast _⟩) m x
  · exact clock_sound _ h _ m 0
  · contradiction

theorem hitClock (w l) (h : clock w = true) : Settles (W w l) := by
  cases w with
  | nil => contradiction
  | cons i w => exact ⟨0,h⟩

theorem padClock (k w l) (h : clock w = true) : Settles (W (pad k w) l) := by
  apply hitClock
  induction k with
  | zero => exact h
  | succ k ih => exact ih

theorem halt (w l) : Settles (B (O :: J w) l) := ⟨3, rfl⟩

end Decidability.M4N2.Counters.T10
