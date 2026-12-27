import Utmost.WordQueue

/-!
# Sampling a sparse set of sites

`Reads p u v` records one pass, not cyclic, over a list `p` of sites of a word
queue (`Utmost/WordQueue.lean`): the bits `u` are read, one per site, and `v`
is what the sites append. A pass extends to any unread suffix of the queue
(`Reads.run`, `Reads.cycle`).

A site with the empty word only removes a bit, so padding a program with
empty sites (`pad`) makes the result independent of the bits that fall on
them. `sparse p` puts fifteen empty sites after every site of `p`; the bits
that matter are then those at every sixteenth position (`Reads.sparse_run`).

Port of `UTMs/Binary14/Sites.lean` in `haskallcurry/UTMs`.
-/

namespace Utmost

namespace WordQueue

open List

/-- One pass over the sites `p`: the bits `u` are read, and `v` is
    appended. -/
inductive Reads : Program → Word → Word → Prop
  | nil : Reads [] [] []
  | cons {p u v} (w : Word) (b : Bool) : Reads p u v →
      Reads (w :: p) (b :: u) (emit b w ++ v)

namespace Reads

variable {p p' : Program} {u u' v v' : Word}

theorem lengths (h : Reads p u v) : u.length = p.length := by
  induction h with
  | nil => rfl
  | cons _ _ _ ih => exact congrArg Nat.succ ih

theorem single (w : Word) (b : Bool) : Reads [w] [b] (emit b w) := by
  simpa only [append_nil] using cons w b nil

theorem append (h : Reads p u v) (h' : Reads p' u' v') :
    Reads (p ++ p') (u ++ u') (v ++ v') := by
  induction h with
  | nil => exact h'
  | cons w b _ ih => rw [cons_append, cons_append, append_assoc]; exact cons w b ih

theorem many {α : Type} (xs : List α) (f : α → Program) (g k : α → Word)
    (h : ∀ a ∈ xs, Reads (f a) (g a) (k a)) :
    Reads (xs.flatMap f) (xs.flatMap g) (xs.flatMap k) := by
  induction xs with
  | nil => exact .nil
  | cons a xs ih => exact (h a (by simp)).append (ih (fun x hx => h x (by simp [hx])))

theorem repeat_site (w : Word) (b : Bool) (n : Nat) :
    Reads (replicate n w) (replicate n b) (copies n (emit b w)) := by
  induction n with
  | zero => exact .nil
  | succ n ih =>
    rw [replicate_succ, replicate_succ, copies_succ]
    exact .cons w b ih

/-- A pass is a run of the queue, whatever follows the sites and the bits. -/
theorem run (h : Reads p u v) (rest : Program) (xs : Word) (hne : p ≠ []) :
    Opt.Reaches₁ tick ⟨p ++ rest, u ++ xs⟩ ⟨rest ++ p, xs ++ v⟩ := by
  induction h generalizing rest xs with
  | nil => contradiction
  | @cons p u v w b h ih =>
    cases p with
    | nil =>
      cases h
      rw [append_nil]
      exact .single rfl
    | cons w' p =>
      have t := ih (rest ++ [w]) (xs ++ emit b w) (by simp)
      rw [append_assoc, singleton_append, append_assoc] at t
      exact .head (by simp only [cons_append, tick, append_assoc]) t.to_reaches

/-- A pass over the whole program brings it back to where it was. -/
theorem cycle (h : Reads p u v) (xs : Word) (hne : p ≠ []) :
    Opt.Reaches₁ tick ⟨p, u ++ xs⟩ ⟨p, xs ++ v⟩ := by
  simpa only [append_nil, nil_append] using h.run [] xs hne

end Reads

/-- `n` empty sites. -/
def pad (n : Nat) : Program := replicate n []

theorem read_pad (xs : Word) : Reads (pad xs.length) xs [] := by
  induction xs with
  | nil => exact .nil
  | cons b xs ih => exact .cons [] b ih

/-- Data no longer than a leading run of empty sites drains. -/
theorem skip_pad (xs : Word) (rest : Program) :
    Opt.Halts tick ⟨pad xs.length ++ rest, xs⟩ := by
  cases xs with
  | nil => cases rest <;> exact Opt.halts_now rfl
  | cons b xs =>
    have h := (read_pad (b :: xs)).run rest [] (by simp [pad])
    rw [append_nil, nil_append] at h
    apply Opt.halts_of_reaches h.to_reaches
    generalize rest ++ pad _ = p
    cases p <;> exact Opt.halts_now rfl

/-- Fifteen empty sites after every site. -/
def sparse (p : Program) : Program := p.flatMap fun w => w :: pad 15

@[simp] theorem length_pad (n : Nat) : (pad n).length = n := length_replicate

@[simp] theorem length_sparse (p : Program) : (sparse p).length = 16 * p.length := by
  induction p with
  | nil => rfl
  | cons w p ih =>
    rw [sparse, flatMap_cons, length_append, length_cons, length_pad, ← sparse, ih, length_cons]
    omega

@[simp] theorem flatten_pad (n : Nat) : (pad n).flatten = [] := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

@[simp] theorem flatten_sparse (p : Program) : (sparse p).flatten = p.flatten := by
  induction p with
  | nil => rfl
  | cons w p ih =>
    rw [sparse, flatMap_cons, flatten_append, flatten_cons, flatten_pad, append_nil, ← sparse, ih]
    rfl

/-- The bits that a sparse program reads are those at every sixteenth
    position. -/
theorem Reads.sparse_run {p : Program} {s v : Word} (h : Reads p s v)
    (xs : Word) (hlen : xs.length = 16 * s.length)
    (hget : ∀ i < s.length, xs[16 * i]? = s[i]?) : Reads (sparse p) xs v := by
  induction h generalizing xs with
  | nil =>
    simp only [length_nil, Nat.mul_zero, length_eq_zero_iff] at hlen
    subst xs; exact .nil
  | @cons p s v w b h ih =>
    rw [length_cons] at hlen
    have hh := hget 0 (by simp)
    obtain ⟨c, ys, rfl⟩ := exists_cons_of_ne_nil (show xs ≠ [] by rintro rfl; simp at hlen)
    simp only [Nat.mul_zero, getElem?_cons_zero, Option.some.injEq] at hh
    subst c
    rw [length_cons] at hlen
    have hr := ih (ys.drop 15) (by rw [length_drop]; omega) (by
      intro i hi
      have ht := hget (i + 1) (by rw [length_cons]; omega)
      rw [show 16 * (i + 1) = 15 + 16 * i + 1 by omega, getElem?_cons_succ,
        getElem?_cons_succ] at ht
      rw [getElem?_drop]
      exact ht)
    have hl := read_pad (ys.take 15)
    rw [length_take, Nat.min_eq_left (by omega)] at hl
    have t := Reads.cons w b (hl.append hr)
    rw [take_append_drop] at t
    exact t

end WordQueue

end Utmost
