import Decidability.M4N2.Narrow.N53.Stream

/-!
# A finite prefix cover for #53

The goal is to reach a particular repeating prefix or run out
of successful T passes. After processing a known prefix, check
both values of the next unknown bit if necessary. We may forget
an initial part of a residual stack, since every output of the
whole stack is an output of its suffix on some input.
-/

namespace Decidability.M4N2.Narrow.N53

open Op

def unpack : Nat → Nat → Word
  | 0, _ => []
  | n+1, x => (if x % 2 == 0 then O else I) :: unpack n (x >>> 1)

/-- The repeated word, nearest cell first. -/
def wall : Word := unpack 49 0x1fe11033e4910

inductive Hit : Word → Prop where
  | wall : Hit (N53.wall ++ w)
  | step : (∀ y, Eval [t] w y → Hit y) → Hit w

def Good (v : Word) : Prop := ∀ w, Hit (v ++ w)

def After (v : Word) (p : Stack) : Prop :=
  ∀ x y, Eval p x y → Hit (v ++ y)

def clip (p : Stack) := p.drop (p.length - 7)

theorem After.clip {v p} (h : After v (N53.clip p)) : After v p := by
  intro x y g
  rw [← List.take_append_drop (p.length - 7) p] at g
  obtain ⟨_, _, a⟩ := g.split
  exact h _ _ a

def Result.check (f : Word → Stack → Bool) : Result → Bool
  | .timeout => false
  | .impossible => true
  | .ok v p => f v p

theorem transfer {n p w x y f v} (h : (read n p w).check f = true)
    (ih : ∀ a q, f a q = true → After (v ++ a) q)
    (g : Eval p (w ++ x) y) : Hit (v ++ y) := by
  have b := read_sound n p w
  cases e : read n p w <;> rw [e] at b h
  · contradiction
  · exact False.elim (b _ _ g)
  · obtain ⟨_, d, rfl⟩ := (b _ _).mp g
    rw [← List.append_assoc]
    exact ih _ _ h _ _ d

def covers (ps : List Word) : Nat → Word → Stack → Bool
  | 0, v, _ => ps.any (·.isPrefixOf v)
  | n+1, v, p =>
    ps.any (·.isPrefixOf v) ||
    (!p.isEmpty &&
      (read 96 (clip p) [O]).check (fun a => covers ps n (v ++ a)) &&
      (read 96 (clip p) [I]).check (fun a => covers ps n (v ++ a)))

theorem covered {ps : List Word} {v p} (g : ∀ u ∈ ps, Good u)
    (e : ps.any (·.isPrefixOf v) = true) : After v p := by
  obtain ⟨u, h, a⟩ := List.any_eq_true.mp e
  obtain ⟨z, rfl⟩ := List.isPrefixOf_iff_prefix.mp a
  intro x y _
  rw [List.append_assoc]
  exact g u h _

theorem Eval.empty {p y} (e : Eval p [] y) : p = [] := by cases e; rfl

theorem covers_sound {ps : List Word} (g : ∀ u ∈ ps, Good u) {n v p}
    (h : covers ps n v p = true) : After v p := by
  induction n generalizing v p with
  | zero => exact covered g h
  | succ n ih =>
    rw [covers, Bool.or_eq_true] at h
    rcases h with a | b
    · exact covered g a
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at b
      apply After.clip
      intro x y e
      match x with
      | [] =>
        have ne : clip p ≠ [] := by
          intro f
          have a := congrArg List.length f
          have z : p ≠ [] := by intro h; rw [h] at b; simp at b
          have d := List.length_pos_iff.mpr z
          simp only [clip, List.length_drop, List.length_nil] at a
          omega
        exact (ne e.empty).elim
      | i :: x =>
        rcases bit i with rfl | rfl
        · exact transfer (x := x) b.1.2 (fun _ _ => ih) e
        · exact transfer (x := x) b.2 (fun _ _ => ih) e

def check (ps : List Word) (v : Word) : Bool :=
  (read 96 [t] v).check (covers ps 13)

theorem check_sound {ps : List Word} {v} (g : ∀ u ∈ ps, Good u)
    (h : check ps v = true) : Good v := by
  intro w
  apply Hit.step
  intro y e
  exact transfer (x := w) (v := []) h (fun _ _ => covers_sound g) e


/- Each row contains a 7-bit length, up to 73 bits of word,
and four 10-bit indices of earlier prefixes. Index 0 is the wall. -/
namespace Certificate

def word (c i : Nat) : Word :=
  let v := c >>> (120*i)
  unpack (v % 128) ((v >>> 7) % (2^73))

def dep (c i j : Nat) := (c >>> (120*i+80+10*j)) % 1024

def row (c i : Nat) : Bool :=
  let ds := [dep c i 0, dep c i 1, dep c i 2, dep c i 3]
  ds.all (· < i) && check (ds.map (word c)) (word c i)

def all (c : Nat) : Nat → Bool
  | 0 => word c 0 == wall
  | n+1 => all c n && row c (n+1)

/-- Check consecutive groups separately so that the kernel can
release temporary terms between groups. -/
def batch (c n : Nat) : Nat → Bool
  | 0 => true
  | m+1 => batch c n m && row c (n+m+1)

theorem extend {c n m} (h : all c n = true) (b : batch c n m = true) :
    all c (n+m) = true := by
  induction m with
  | zero => exact h
  | succ m ih =>
    rw [batch, Bool.and_eq_true] at b
    rw [Nat.add_succ, all, Bool.and_eq_true]
    exact ⟨ih b.1, b.2⟩

theorem sound {c n} (h : all c n = true) : ∀ i, i ≤ n → Good (word c i) := by
  induction n with
  | zero =>
    intro i f
    cases Nat.eq_zero_of_le_zero f
    rw [all, beq_iff_eq] at h
    rw [h]
    exact fun _ => .wall
  | succ n ih =>
    rw [all, Bool.and_eq_true] at h
    have g := ih h.1
    intro i b
    rcases Nat.lt_or_eq_of_le b with z | rfl
    · exact g i (Nat.le_of_lt_succ z)
    · have a := h.2
      simp only [row, Bool.and_eq_true] at a
      apply check_sound _ a.2
      intro u d
      obtain ⟨j, k, rfl⟩ := List.mem_map.mp d
      exact g j (Nat.le_of_lt_succ (of_decide_eq_true (List.all_eq_true.mp a.1 j k)))

theorem hits {c n} (h : all c n = true) (b : word c n = []) (w) : Hit w := by
  have g := sound h _ (Nat.le_refl _)
  rw [b] at g
  exact g w

end Certificate

end Decidability.M4N2.Narrow.N53
