import Decidability.M4N2.Gliders.T19M7.Shared.T19Twin

/-!
# Escape and visits on the two machines

The anchor is the left edge on T19 and the right edge on M7.
For every finite interval at that end a natural number potential
never increases, and decreases at every visit. Moving through
the anchor ends in a simple sweep in the opposite direction.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Far

open Utmost

inductive Side where
  | t19
  | m7

open Side
abbrev Cfg := Config 4 2
def tm : Side → TM 4 2
  | t19 => Live.M
  | m7 => Sister.machine

def behind : Side → Tape 2 → Word
  | t19, t => t.left
  | m7, t => t.right

/-- Truncate the binary weights to the n cells closest to the anchor.
Subtracting one makes a unit of strict progress available at any scale. -/
def cap : Nat → Nat
  | 0 => 0
  | i+1 => 2 * cap i + 1

theorem cap_pow (n : Nat) : cap n + 1 = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [cap,Nat.pow_succ,← ih]; omega

def digits (n : Nat) : Word → Nat
  | [] => 0
  | b :: w => digits n w + cap (n - w.length) * b.val

def credit (n : Nat) (w : Word) (s a : Nat) :=
  2 * (digits n w + cap (n - w.length) * s) + min n (w.length + a)

def tick (n d : Nat) : Nat := if d+2 < n then 1 else 0

variable {n d s a t b : Nat} {w : Word} {u : Fin 2} {m : Side} {c : Cfg}

theorem anchor (n : Nat) (w : Word) (u : Fin 2)
    (e : t ≤ u.val) (a0 : a ≤ 2) (g : b ≤ a ∨ (0 < s ∧ b ≤ a+2)) :
    credit n w t b + tick n (u :: w).length ≤ credit n (u :: w) s a := by
  unfold credit tick
  rw [digits,List.length_cons]
  have q := Nat.mul_le_mul_left (cap (n - w.length)) e
  rcases g with h | ⟨h,f⟩
  · split <;> omega
  · by_cases r : w.length+1 < n
    · have j := Nat.mul_le_mul_left (cap (n-(w.length+1))) h
      rw [show n-(w.length+1) = n-(w.length+2)+1 by omega,cap] at j ⊢
      rw [Nat.mul_one] at j
      split <;> omega
    · split <;> omega

theorem leave (n : Nat) (w : Word) (u : Fin 2)
    (e : u.val < s) (f : t ≤ 2) (g : b ≤ a) :
    credit n (u :: w) t b + tick n w.length ≤ credit n w s a := by
  unfold credit tick
  rw [digits,List.length_cons]
  by_cases h : w.length < n
  · have j := Nat.mul_le_mul_left (cap (n-w.length)) e
    rw [Nat.mul_succ] at j
    have r := Nat.mul_le_mul_left (cap (n-(w.length+1))) f
    have p : cap (n-w.length) = 2 * cap (n-(w.length+1)) + 1 :=
      by rw [← cap,show (n-(w.length+1)).succ = n-w.length by omega]
    split <;> omega
  · simp only [show n-w.length = 0 by omega,show n-(w.length+1) = 0 by omega,
      cap,Nat.zero_mul]
    split <;> omega

theorem bounce (n : Nat) (w : Word) (s : Nat) :
    credit n (O :: w) s 0 + tick n w.length ≤ credit n w s 2 := by
  unfold credit tick
  rw [digits,List.length_cons,show O.val = 0 by rfl,Nat.mul_zero]
  have p : cap (n-(w.length+1)) ≤ cap (n-w.length) := by
    by_cases h : w.length < n
    · have q : cap (n-w.length) = 2 * cap (n-(w.length+1)) + 1 :=
        by rw [← cap,show (n-(w.length+1)).succ = n-w.length by omega]
      omega
    · rw [show n-w.length = 0 by omega,show n-(w.length+1) = 0 by omega]; exact Nat.le_refl _
  have j := Nat.mul_le_mul_right s p
  split <;> omega

def score : Side → Fin 4 → Tape 2 → Nat
  | t19,q,r => match q.val with
    | 1 => 2
    | 3 => if r.head = O then (r.right.headD O).val else 1
    | _ => r.head.val
  | m7,q,r => match q.val with
    | 0 => 2
    | 1 => if r.head = O then 2 else 1
    | _ => r.head.val

def phase (m : Side) (q : Fin 4) : Nat := match m with
  | t19 => if q.val ≥ 2 then 2 else 0
  | m7 => 0

def rank (m : Side) (n : Nat) : Cfg → Nat
  | .halted _ => 0
  | .running q r => credit n (behind m r) (score m q r) (phase m q)

def depth (m : Side) : Cfg → Nat
  | .halted r | .running _ r => (behind m r).length

def toward : Side → Dir
  | t19 => .L
  | m7 => .R

def jump (m : Side) : Cfg → Int
  | .halted _ => 0
  | .running q r =>
    match (tm m).trans q r.head with
    | .halt => 0
    | .step _ d _ => if d = toward m then -1 else 1

def Cut (m : Side) (c : Cfg) : Prop := depth m c = 0 ∧ jump m c = -1

theorem states (q : Fin 4) : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 :=
  (by decide : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) q

theorem fall19 (n : Nat) (q : Fin 4) (l : Word) (i : Fin 2) (r : Word)
    (h : ¬Cut t19 (.running q ⟨l,i,r⟩)) :
    rank t19 n (step (tm t19) (.running q ⟨l,i,r⟩)) + tick n l.length ≤
      rank t19 n (.running q ⟨l,i,r⟩) := by
  rcases states q with rfl | rfl | rfl | rfl <;> rcases bit i with rfl | rfl
  · cases l with
    | nil => exact (h ⟨rfl,rfl⟩).elim
    | cons j l =>
      exact anchor (t := j.val) (s := 0) (a := 0) (b := 0)
        n l j (Nat.le_refl _) (by decide) (.inl (by decide))
  · cases r <;> exact leave (t := 2) (s := 1) (a := 0) (b := 0)
      n l O (by decide) (by decide) (by decide)
  · cases l with
    | nil => exact (h ⟨rfl,rfl⟩).elim
    | cons j l =>
      exact anchor (t := j.val) (s := 2) (a := 0) (b := 2)
        n l j (Nat.le_refl _) (by decide) (.inr ⟨by decide,by decide⟩)
  · cases r with
    | nil =>
      exact leave (t := 0) (s := 2) (a := 0) (b := 0)
        n l I (by decide) (by decide) (by decide)
    | cons j r =>
      exact leave (t := j.val) (s := 2) (a := 0) (b := 0)
        n l I (by decide) (by omega) (by decide)
  · cases l with
    | nil => exact (h ⟨rfl,rfl⟩).elim
    | cons j l =>
      rcases bit j with rfl | rfl
      · exact anchor (t := 0) (s := 0) (a := 2) (b := 2)
          n l O (by decide) (by decide) (.inl (by decide))
      · exact anchor (t := 1) (s := 0) (a := 2) (b := 2)
          n l I (by decide) (by decide) (.inl (by decide))
  · change 0 + tick n l.length ≤ credit n l 1 2
    unfold credit tick
    split <;> omega
  · cases r with
    | nil => exact bounce n l 0
    | cons j r => exact bounce n l j.val
  · cases l with
    | nil => exact (h ⟨rfl,rfl⟩).elim
    | cons j l =>
      exact anchor (t := j.val) (s := 1) (a := 2) (b := 2)
        n l j (Nat.le_refl _) (by decide) (.inl (by decide))

theorem fall7 (n : Nat) (q : Fin 4) (l : Word) (i : Fin 2) (r : Word)
    (h : ¬Cut m7 (.running q ⟨l,i,r⟩)) :
    rank m7 n (step (tm m7) (.running q ⟨l,i,r⟩)) + tick n r.length ≤
      rank m7 n (.running q ⟨l,i,r⟩) := by
  rcases states q with rfl | rfl | rfl | rfl <;> rcases bit i with rfl | rfl
  · change 0 + tick n r.length ≤ credit n r 2 0
    unfold credit tick
    split
    · have h : cap (n-r.length) = 2 * cap (n-(r.length+1)) + 1 :=
        by rw [← cap,show (n-(r.length+1)).succ = n-r.length by omega]
      omega
    · omega
  · cases l with
    | nil =>
      exact leave (t := 2) (s := 2) (a := 0) (b := 0)
        n r I (by decide) (by decide) (by decide)
    | cons j l =>
      rcases bit j with rfl | rfl
      · exact leave (t := 2) (s := 2) (a := 0) (b := 0)
          n r I (by decide) (by decide) (by decide)
      · exact leave (t := 1) (s := 2) (a := 0) (b := 0)
          n r I (by decide) (by decide) (by decide)
  · cases l <;> exact leave (t := 2) (s := 2) (a := 0) (b := 0)
      n r I (by decide) (by decide) (by decide)
  · cases r with
    | nil => exact (h ⟨rfl,rfl⟩).elim
    | cons j r =>
      exact anchor (t := j.val) (s := 1) (a := 0) (b := 0)
        n r j (Nat.le_refl _) (by decide) (.inl (by decide))
  · cases r with
    | nil => exact (h ⟨rfl,rfl⟩).elim
    | cons j r =>
      exact anchor (t := j.val) (s := 0) (a := 0) (b := 0)
        n r j (Nat.le_refl _) (by decide) (.inl (by decide))
  · cases l with
    | nil =>
      exact leave (t := 0) (s := 1) (a := 0) (b := 0)
        n r O (by decide) (by decide) (by decide)
    | cons j l =>
      exact leave (t := j.val) (s := 1) (a := 0) (b := 0)
        n r O (by decide) (by omega) (by decide)
  · cases r with
    | nil => exact (h ⟨rfl,rfl⟩).elim
    | cons j r =>
      exact anchor (t := j.val) (s := 0) (a := 0) (b := 0)
        n r j (Nat.le_refl _) (by decide) (.inl (by decide))
  · cases l <;> exact leave (t := 2) (s := 1) (a := 0) (b := 0)
      n r O (by decide) (by decide) (by decide)

theorem fall (n : Nat) (h : ¬Cut m c) (a : c.isHalted = false) :
    rank m n (step (tm m) c) + tick n (depth m c) ≤ rank m n c := by
  cases c with
  | halted => contradiction
  | running q r =>
    obtain ⟨l,i,r⟩ := r
    cases m
    · exact fall19 n q l i r h
    · exact fall7 n q l i r h

theorem digits_bound (n : Nat) (w : Word) :
    digits n w + 2 * cap (n - w.length) ≤ 2 * cap n := by
  induction w with
  | nil => simp [digits]
  | cons j w ih =>
    rw [digits,List.length_cons]
    have h := Nat.mul_le_mul_left (cap (n - w.length)) (show j.val ≤ 1 by omega)
    rw [Nat.mul_one] at h
    by_cases g : w.length < n
    · have p : cap (n-w.length) = 2 * cap (n-(w.length+1)) + 1 :=
        by rw [← cap,show (n-(w.length+1)).succ = n-w.length by omega]
      omega
    · rw [show n-(w.length+1) = 0 by omega,cap]
      omega

theorem rank_bound (m : Side) (n : Nat) (c : Cfg) : rank m n c ≤ 4 * (2^n-1) + n := by
  cases c with
  | halted => exact Nat.zero_le _
  | running q r =>
    have h : score m q r ≤ 2 := by
      obtain ⟨l,i,r⟩ := r
      cases m <;> rcases states q with rfl | rfl | rfl | rfl <;>
        rcases bit i with rfl | rfl <;> first | exact Nat.le_refl _ | exact (by decide : (0 : Nat) ≤ 2) | exact (by decide : (1 : Nat) ≤ 2) |
          exact Nat.le_trans (show (r.headD O).val ≤ 1 from Nat.le_of_lt_succ (r.headD O).isLt) (by decide)
    have e := Nat.mul_le_mul_left (cap (n - (behind m r).length)) h
    have g := digits_bound n (behind m r)
    have u := cap_pow n
    rw [rank,credit]
    omega

abbrev atTime (m : Side) (c : Cfg) (i : Nat) := run (tm m) i c

theorem at_succ (m : Side) (c : Cfg) (i : Nat) :
    atTime m c (i+1) = step (tm m) (atTime m c i) := by
  rw [atTime,run_add]; rfl

def visits (m : Side) (n : Nat) (c : Cfg) : Nat → Nat
  | 0 => 0
  | i+1 => visits m n c i + tick n (depth m (atTime m c i))

def Inside (m : Side) (c : Cfg) (k : Nat) : Prop :=
  ∀ i, i < k → ¬Cut m (atTime m c i) ∧ (atTime m c i).isHalted = false

theorem account (n : Nat) {k : Nat} (h : Inside m c k) :
    rank m n (atTime m c k) + visits m n c k ≤ rank m n c := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    obtain ⟨p,q⟩ := h k (Nat.lt_succ_self _)
    have a := fall n p q
    have d := ih (fun i r => h i (by omega))
    rw [at_succ,visits]
    omega

theorem counted (d : Nat) {k : Nat} (h : Inside m c k) :
    visits m (d+3) c k ≤ 4 * (2^(d+3)-1) + (d+3) :=
  Nat.le_trans (Nat.le_trans (Nat.le_add_left _ _) (account _ h)) (rank_bound _ _ _)

def pos (m : Side) (c : Cfg) : Nat → Int
  | 0 => 0
  | i+1 => pos m c i + jump m (atTime m c i)

theorem depth_jump (h : ¬Cut m c) :
    (depth m (step (tm m) c) : Int) = depth m c + jump m c := by
  cases c with
  | halted => simp [step, jump]
  | running q r =>
    obtain ⟨l,i,r⟩ := r
    simp only [step,Cut,jump] at h ⊢
    cases t : (tm m).trans q i with
    | halt => cases m <;> simp [depth]
    | step b dir j =>
      rw [t] at h
      cases m <;> cases dir <;> cases l <;> cases r <;>
        simp [toward,depth,behind,Tape.move,Tape.moveLeft,Tape.moveRight] at h ⊢ <;> omega

theorem anchored {k : Nat} (h : ∀ i, i < k → ¬Cut m (atTime m c i)) :
    (depth m (atTime m c k) : Int) = depth m c + pos m c k := by
  induction k with
  | zero => simp [atTime,run,pos]
  | succ k ih =>
    rw [pos,at_succ,depth_jump (h k (Nat.lt_succ_self _)),ih (fun i r => h i (by omega))]
    omega

def Sweep : Side → Cfg → Prop
  | t19,.running q r => q = 0 ∧ r.head = O ∧ r.left = []
  | m7,.running q r => (q = 2 ∨ q = 3) ∧ r.head = O ∧ r.right = []
  | _,.halted _ => False

theorem sweeps (h : Sweep m c) :
    Sweep m (step (tm m) c) ∧ jump m c = -1 ∧ c.isHalted = false := by
  cases c with
  | halted => cases m <;> contradiction
  | running q r =>
    obtain ⟨l,i,r⟩ := r
    cases m
    · obtain ⟨rfl,rfl,rfl⟩ := h
      exact ⟨⟨rfl,rfl,rfl⟩,rfl,rfl⟩
    · obtain ⟨g,rfl,rfl⟩ := h
      rcases g with rfl | rfl
      · exact ⟨⟨.inr rfl,rfl,rfl⟩,rfl,rfl⟩
      · exact ⟨⟨.inl rfl,rfl,rfl⟩,rfl,rfl⟩

theorem cut_sweeps (h : Cut m c) : Sweep m (atTime m c 4) := by
  obtain ⟨e,h⟩ := h
  cases c with
  | halted => contradiction
  | running q r =>
    obtain ⟨l,i,r⟩ := r
    cases m
    · have a : l = [] := List.eq_nil_of_length_eq_zero e
      subst l
      rcases states q with rfl | rfl | rfl | rfl <;> rcases bit i with rfl | rfl <;>
        first | contradiction | exact ⟨rfl,rfl,rfl⟩
    · have a : r = [] := List.eq_nil_of_length_eq_zero e
      subst r
      rcases states q with rfl | rfl | rfl | rfl <;> rcases bit i with rfl | rfl <;>
        first | contradiction | exact ⟨.inl rfl,rfl,rfl⟩ | exact ⟨.inr rfl,rfl,rfl⟩

theorem sweeping (h : Sweep m (atTime m c n)) (k : Nat) :
    Sweep m (atTime m c (n+k)) ∧ pos m c (n+k) = pos m c n - k := by
  induction k with
  | zero => exact ⟨h,by simp⟩
  | succ k ih =>
    obtain ⟨a,p⟩ := ih
    obtain ⟨e,g,_⟩ := sweeps a
    rw [← Nat.add_assoc,at_succ,pos,g,p]
    exact ⟨e,by omega⟩

theorem cuts_out (h : Cut m (atTime m c n)) : ¬ Halts (tm m) c := by
  have t : Sweep m (atTime m c (n+4)) := by
    rw [atTime,run_add]
    exact cut_sweeps h
  rintro ⟨k,d⟩
  have p := (sweeps (sweeping t k).1).2.2
  rw [atTime,Nat.add_comm,run_add] at p
  cases e : run (tm m) k c with
  | halted v => rw [e,run_halted] at p; contradiction
  | running => rw [e] at d; contradiction

theorem max_seen (f : Nat → Nat) (k : Nat) (h : ∀ i, f i ≤ k) :
    ∃ i, ∀ j, f j ≤ f i := by
  induction k with
  | zero => exact ⟨0,fun j => Nat.le_trans (h j) (Nat.zero_le _)⟩
  | succ k ih =>
    by_cases q : ∃ i, f i = k+1
    · obtain ⟨i,e⟩ := q
      exact ⟨i,fun j => e.symm ▸ h j⟩
    · apply ih
      intro i
      have a : f i ≠ k+1 := fun e => q ⟨_,e⟩
      have := h i
      omega

theorem visits_up (m : Side) (n : Nat) (c : Cfg) {i j : Nat} (h : i ≤ j) :
    visits m n c i ≤ visits m n c j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [visits]; omega

theorem leaves (h : ¬ Halts (tm m) c) (q : ∀ n, ¬ Cut m (atTime m c n)) (d : Nat) :
    ∃ i, ∀ j, i ≤ j → d < depth m (atTime m c j) := by
  have inside (k : Nat) : Inside m c k := by
    intro i _
    exact ⟨q i,Bool.eq_false_iff.mpr (fun e => h ⟨_,e⟩)⟩
  obtain ⟨i,g⟩ := max_seen (visits m (d+3) c) _ (fun k => counted d (inside k))
  refine ⟨i,fun j a => ?_⟩
  have e := g (j+1)
  have f := visits_up m (d+3) c a
  rw [visits,tick] at e
  split at e <;> omega

/-- Positive displacement is right on T19 and left on M7. -/
theorem escape (h : ¬Halts (tm m) c) :
    (∃ i, ∀ j, pos m c (i+j) = pos m c i - j) ∨
    (∀ d : Nat, ∃ i, ∀ j, i ≤ j → (d : Int) < pos m c j) := by
  by_cases a : ∃ i, Cut m (atTime m c i)
  · obtain ⟨i,e⟩ := a
    have q : Sweep m (atTime m c (i+4)) := by
      rw [atTime,run_add]
      exact cut_sweeps e
    exact .inl ⟨_,fun j => (sweeping q j).2⟩
  · have q : ∀ i, ¬Cut m (atTime m c i) := fun i h => a ⟨i,h⟩
    apply Or.inr
    intro d
    obtain ⟨i,e⟩ := leaves h q (depth m c+d)
    refine ⟨i,fun j r => ?_⟩
    have g := anchored (k := j) (fun u _ => q u)
    have t := e j r
    omega

theorem no_recurrence (h : ¬Halts (tm m) c) (z : Int) :
    ∃ i, ∀ j, i ≤ j → pos m c j ≠ z := by
  rcases escape h with ⟨i,g⟩ | t
  · refine ⟨i+(pos m c i-z).toNat+1,fun j r => ?_⟩
    have a := g (j-i)
    rw [show i+(j-i)=j by omega] at a
    omega
  · obtain ⟨i,g⟩ := t z.toNat
    refine ⟨i,fun j r => ?_⟩
    have := g j r
    omega

/-- Exact halting bounded in space. Include the halting transition,
which does not move the head. -/
def Within (m : Side) (d : Nat) (c : Cfg) : Prop :=
  ∃ k, (atTime m c k).isHalted = true ∧ ∀ i, i < k → depth m (atTime m c i) ≤ d

def probe (m : Side) (d : Nat) : Nat → Cfg → Bool
  | 0,c => c.isHalted
  | k+1,c =>
    c.isHalted || (decide (depth m c ≤ d) && probe m d k (step (tm m) c))

def test (m : Side) (d : Nat) (c : Cfg) := probe m d (rank m (d+3) c) c

theorem sufficient (h : probe m d n c = true) : Within m d c := by
  induction n generalizing c with
  | zero => exact ⟨0,h,by intro i a; omega⟩
  | succ n ih =>
    rw [probe,Bool.or_eq_true] at h
    rcases h with a | b
    · exact ⟨0,a,by intro i a; omega⟩
    rw [Bool.and_eq_true,decide_eq_true_eq] at b
    obtain ⟨k,g,f⟩ := ih b.2
    refine ⟨k+1,g,?_⟩
    intro i p
    cases i
    · exact b.1
    · exact f _ (Nat.lt_of_succ_lt_succ p)

theorem enough (h : Within m d c) (a : rank m (d+3) c ≤ n) : probe m d n c = true := by
  induction n generalizing c with
  | zero =>
    cases u : c.isHalted with
    | true => exact u
    | false =>
      obtain ⟨k,p,f⟩ := h
      cases k
      · exact (Bool.false_ne_true (u.symm.trans p)).elim
      · have q : ¬Cut m c := fun r => cuts_out (n := 0) r ⟨_,p⟩
        have b := fall (d+3) q u
        have z : depth m c ≤ d := f 0 (Nat.zero_lt_succ _)
        rw [tick,if_pos (by omega)] at b
        exfalso; omega
  | succ n ih =>
    rw [probe,Bool.or_eq_true]
    cases u : c.isHalted with
    | true => exact .inl rfl
    | false =>
      obtain ⟨k,p,f⟩ := h
      cases k
      · exact (Bool.false_ne_true (u.symm.trans p)).elim
      · have q : ¬Cut m c := fun r => cuts_out (n := 0) r ⟨_,p⟩
        have b := fall (d+3) q u
        have z : depth m c ≤ d := f 0 (Nat.zero_lt_succ _)
        rw [tick,if_pos (by omega)] at b
        apply Or.inr
        rw [Bool.and_eq_true,decide_eq_true_eq]
        exact ⟨z,ih ⟨_,p,fun i r => f (i+1) (Nat.succ_lt_succ r)⟩ (by omega)⟩

theorem test_iff (m : Side) (d : Nat) (c : Cfg) : test m d c = true ↔ Within m d c :=
  ⟨sufficient,fun h => enough h (Nat.le_refl _)⟩

theorem halts_iff (m : Side) (c : Cfg) : Halts (tm m) c ↔ ∃ d, test m d c = true := by
  constructor
  · rintro ⟨k,e⟩
    have q : ∀ i, i < k → ¬Cut m (atTime m c i) :=
      fun _ _ z => cuts_out z ⟨_,e⟩
    have bound (i) (p : i ≤ k) : depth m (atTime m c i) ≤ depth m c + i := by
      induction i with
      | zero => exact Nat.le_refl _
      | succ i ih =>
        rw [at_succ]
        have v := depth_jump (q i p)
        have r : jump m (atTime m c i) ≤ 1 := by
          cases atTime m c i with
          | halted => exact (by decide : (0 : Int) ≤ 1)
          | running s t => rw [jump]; split <;> first | decide | split <;> decide
        have := ih (by omega)
        omega
    exact ⟨_,(test_iff _ (depth m c + k) _).mpr ⟨k,e,fun i p =>
      Nat.le_trans (bound i (by omega)) (by omega)⟩⟩
  · rintro ⟨d,h⟩
    obtain ⟨k,e,_⟩ := (test_iff _ _ _).mp h
    exact ⟨k,e⟩

end Decidability.M4N2.Gliders.Scan.T19.Power.Far
