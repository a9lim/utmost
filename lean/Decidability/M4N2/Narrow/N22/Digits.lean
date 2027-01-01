/-!
# Left scans of #22 on digits

Digits O and I stand for 0 and 10 (nearest cell first). A return
in D leaves a leading 0, a return in C a leading 10. The payload
omits that prefix. Only successful returns occur in the relation.
-/

namespace Decidability.M4N2.Narrow.N22

abbrev O : Fin 2 := 0
abbrev I : Fin 2 := 1
abbrev Word := List (Fin 2)
abbrev W (x : Word) := I :: x
abbrev Q (x : Word) := O :: O :: O :: x
abbrev U (x : Word) := O :: O :: I :: x
abbrev V (x : Word) := O :: I :: x

inductive Out where
  | d (x : Word)
  | c (x : Word)

open Out

def m : Out → Out
  | d x => c x
  | c x => d (W x)

inductive Read : Word → Out → Prop where
  | zero : Read x a → Read (O :: x) (m a)
  | hit : Read (W (W x)) (d (Q x))
  | first : Read x (c y) → Read (W (O :: x)) (d (U y))
  | second : Read x (d y) → Read (W y) (c z) → Read (W (O :: x)) (d (V z))
  | third : Read x (d y) → Read (W y) (d z) → Read (W z) a →
      Read (W (O :: x)) (m a)

abbrev G (x : Word) := Read (W x)
abbrev Probe (x : Word) := G (Q x)

def mass : Word → Nat
  | [] => 0
  | i :: x => mass x + (i.val + 1)

def size : Out → Nat
  | d x => mass x + 1
  | c x => mass x + 2

theorem size_m (a) : size (m a) = size a + 1 := by
  cases a <;> rfl

theorem Read.size_eq {x a} (h : Read x a) : size a = mass x := by
  induction h <;> (try rw [size_m]) <;> simp [size, W, mass, O, I] at * <;> omega

variable {x y z : Word} {a : Out}

theorem invO (h : Read (O :: x) a) : ∃ b, Read x b ∧ a = m b := by
  cases h with
  | zero g => exact ⟨_, g, rfl⟩

theorem invW (h : G (W x) a) : a = d (Q x) := by
  cases h
  rfl

theorem invG (h : G (O :: x) a) :
    (∃ y, Read x (c y) ∧ a = d (U y)) ∨
    (∃ y z, Read x (d y) ∧ G y (c z) ∧ a = d (V z)) ∨
    ∃ y z b, Read x (d y) ∧ G y (d z) ∧ G z b ∧ a = m b := by
  cases h with
  | first g => exact .inl ⟨_,g,rfl⟩
  | second g k => exact .inr (.inl ⟨_,_,g,k,rfl⟩)
  | third g k l => exact .inr (.inr ⟨_,_,_,g,k,l,rfl⟩)

theorem invQ (h : Read (Q x) a) : ∃ b, Read x b ∧ a = m (m (m b)) := by
  obtain ⟨a1,g1,rfl⟩ := invO h
  obtain ⟨a2,g2,rfl⟩ := invO g1
  obtain ⟨a3,g,rfl⟩ := invO g2
  exact ⟨_,g,rfl⟩

theorem invU (h : G (U x) a) :
    (∃ y, G x (d y) ∧ a = d (U y)) ∨
    ∃ y b, G x (c y) ∧ Probe y b ∧ a = m b := by
  rcases invG h with ⟨_,g,rfl⟩ | ⟨_,_,g,k,rfl⟩ | ⟨_,_,_,g,k,l,rfl⟩
  · obtain ⟨b,t,e⟩ := invO g
    cases b <;> cases e
    exact .inl ⟨_,t,rfl⟩
  · obtain ⟨b,_,e⟩ := invO g
    cases b <;> cases e
    cases invW k
  · obtain ⟨b,t,e⟩ := invO g
    cases b <;> cases e
    cases invW k
    exact .inr ⟨_,_,t,l,rfl⟩

def S : Nat → Word → Word
  | 0, x => U (W x)
  | i+1, x => W (S i x)

theorem invProbe (h : Probe x a) :
    (∃ y, Read x (c y) ∧ a = d (S 0 y)) ∨
    ∃ y b, Read x (d y) ∧ Probe y b ∧ a = m b := by
  rcases invG h with ⟨_,g,rfl⟩ | ⟨_,_,g,k,rfl⟩ | ⟨_,_,_,g,k,l,rfl⟩
  · obtain ⟨_,g,e⟩ := invO g
    obtain ⟨b,t,rfl⟩ := invO g
    cases b <;> cases e
    exact .inl ⟨_,t,rfl⟩
  · obtain ⟨_,g,e⟩ := invO g
    obtain ⟨b,_,rfl⟩ := invO g
    cases b <;> cases e
    cases invW k
  · obtain ⟨_,g,e⟩ := invO g
    obtain ⟨b,t,rfl⟩ := invO g
    cases b <;> cases e
    cases invW k
    exact .inr ⟨_,_,t,l,rfl⟩

theorem massS (i x) : mass (S i x) = mass x + 6 + 2*i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [S, W, mass, ih]; simp [I]; omega

inductive Shape : Out → Prop where
  | d {i x} : Shape (.d (S i x))
  | c {i x} : Shape (.c (S i x))

theorem probeShape (h : Probe x a) : Shape a := by
  generalize e : mass x = n
  induction n using Nat.strongRecOn generalizing x a with
  | _ n ih =>
    rcases invProbe h with ⟨_,_,rfl⟩ | ⟨y,b,g,t,rfl⟩
    · exact .d
    have l : mass y + 1 = mass x := g.size_eq
    cases ih (mass y) (by omega) t rfl with
    | d => exact .c
    | @c i w => exact .d (i := i+1)

theorem tail_lt {i} (h : Probe x (d (S i y))) : mass y < mass x := by
  have e : mass (S i y) + 1 = mass x + 5 := h.size_eq
  rw [massS] at e
  omega

end Decidability.M4N2.Narrow.N22
