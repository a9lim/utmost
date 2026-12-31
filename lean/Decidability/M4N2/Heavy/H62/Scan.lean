/-!
# Right excursions for #62

For `0LB---_1LC0RD_0LD1LA_0RB1RB` the states that enter a cell
from its left are B and D. Record a D excursion by its exit state
and its output with the first bit removed. That bit is determined by
the state. B on 1 calls D on the tail. B on 0 returns immediately.

A language stable under both excursions lifts to the language with
one more arbitrary symbol. This reduces totality on all words to
finding one stable language containing the blank.
-/

namespace Decidability.M4N2.Heavy.H62

abbrev Word := List (Fin 2)
abbrev O : Fin 2 := 0
abbrev I : Fin 2 := 1

theorem bit (i : Fin 2) : i = O ∨ i = I :=
  (by decide : ∀ i : Fin 2, i = O ∨ i = I) i

inductive Phase where
  | a | c | d

open Phase

def first : Phase → Fin 2
  | a | c => I
  | d => O

/-- D on `w` exits one cell to the left in `q` with `first q :: x`. -/
inductive F : Word → Phase → Word → Prop where
  | nil : F [] d [I]
  | o : F [O] d [I]
  | i : F [I] a [I]
  | oo : F (O :: O :: w) d (I :: w)
  | io : F (I :: O :: w) a (I :: w)
  | oa : F w a x → F (O :: I :: w) c (O :: I :: x)
  | oc : F w c x → F (O :: I :: w) d (I :: I :: x)
  | od : F w d x → F (O :: I :: w) d (I :: I :: x)
  | ic : F w c x → F (I :: I :: w) a (I :: I :: x)
  | id : F w d x → F (I :: I :: w) a (I :: I :: x)
  | ia : F w a x → F (O :: I :: x) q y → F (I :: I :: w) d (I :: y)

/-- One B excursion whose output belongs to `S`. -/
inductive FromB (S : Word → Prop) : Word → Prop where
  | nil : S [I] → FromB S []
  | zero : S (I :: w) → FromB S (O :: w)
  | one : F w q x → S (O :: I :: x) → FromB S (I :: w)

def FromD (S : Word → Prop) (w : Word) : Prop :=
  ∃ q x, F w q x ∧ S (first q :: x)

structure Ready (S : Word → Prop) (w : Word) : Prop where
  b : FromB S w
  d : FromD S w

def Stable (S : Word → Prop) : Prop := ∀ ⦃w⦄, S w → Ready S w

inductive More (S : Word → Prop) : Word → Prop where
  | cons (i : Fin 2) : S w → More S (i :: w)

variable {S : Word → Prop} {w : Word}

theorem Stable.ones (h : Stable S) (p : S w) :
    ∃ q x, F w q x ∧ S (I :: x) := by
  obtain ⟨q, x, f, u⟩ := (h p).d
  refine ⟨q, x, f, ?_⟩
  cases q with
  | a | c => exact u
  | d =>
    have t : FromB S (O :: x) := (h u).b
    cases t with
    | zero g => exact g

theorem Stable.more (h : Stable S) : Stable (More S) := by
  intro u g
  cases g with
  | @cons w i p =>
    constructor
    · rcases bit i with rfl | rfl
      · exact .zero (.cons I p)
      · obtain ⟨_, _, f, v⟩ := h.ones p
        exact .one f (.cons O v)
    · cases (h p).b with
      | nil v =>
        rcases bit i with rfl | rfl
        · exact ⟨_, _, .o, .cons _ v⟩
        · exact ⟨_, _, .i, .cons _ v⟩
      | zero v =>
        rcases bit i with rfl | rfl
        · exact ⟨_, _, .oo, .cons _ v⟩
        · exact ⟨_, _, .io, .cons _ v⟩
      | @one w q x f v =>
        have g : S (I :: I :: x) := by
          cases (h v).b with
          | zero g => exact g
        rcases bit i with rfl | rfl
        · cases q with
          | a => exact ⟨_, _, .oa f, .cons _ v⟩
          | c => exact ⟨_, _, .oc f, .cons _ g⟩
          | d => exact ⟨_, _, .od f, .cons _ g⟩
        · cases q with
          | a =>
            obtain ⟨_, _, t, z⟩ := h.ones v
            exact ⟨_, _, .ia f t, .cons _ z⟩
          | c => exact ⟨_, _, .ic f, .cons _ g⟩
          | d => exact ⟨_, _, .id f, .cons _ g⟩

theorem Stable.cover (h : Stable S) (init : S []) (w : Word) :
    ∃ U, Stable U ∧ U w := by
  induction w with
  | nil => exact ⟨S, h, init⟩
  | cons i _ ih =>
    obtain ⟨U, f, v⟩ := ih
    exact ⟨More U, f.more, .cons i v⟩

theorem Stable.total (h : Stable S) (init : S []) (w : Word) :
    ∃ q x, F w q x := by
  obtain ⟨_, f, v⟩ := h.cover init w
  obtain ⟨q, x, p, _⟩ := (f v).d
  exact ⟨q, x, p⟩

end Decidability.M4N2.Heavy.H62
