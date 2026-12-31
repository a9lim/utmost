/-!
# Returns of #29 preserving the number of adjacent 11s

The scan starts in B on 0w and finishes on its left neighbour with
right word 0x. Write L for the digit 0, K for 10 and S for two Ls.
Only scans which preserve the pair count appear in `Clean`. The two
cases that read an adjacent 11 are handled by descent in `Scan`.

Adding K to the input adds S to the output and cycles D → B → A → D.
Adding S to the input is simple after D, impossible after A, and
requires a second scan after B. The shape theorem below explains
why that second scan can only return in D when it preserves the count.
-/

namespace Decidability.M4N2.Heavy.H29

abbrev O : Fin 2 := 0
abbrev I : Fin 2 := 1
abbrev Word := List (Fin 2)
abbrev L (w : Word) : Word := O :: w
abbrev K (w : Word) : Word := I :: O :: w
abbrev S (w : Word) : Word := L (L w)

def ks : Nat → Word → Word
  | 0, w => w
  | n+1, w => K (ks n w)

def ss : Nat → Word → Word
  | 0, w => w
  | n+1, w => S (ss n w)

inductive Phase where
  | a | b | d
  deriving DecidableEq, Repr

open Phase

def spin : Phase → Phase
  | a => d
  | d => b
  | b => a

def turn : Nat → Phase → Phase
  | 0, q => q
  | n+1, q => spin (turn n q)

theorem turn_three (n q) : turn (n+3) q = turn n q := by
  change spin (spin (spin (turn n q))) = turn n q
  cases turn n q <;> rfl

theorem turn_mul (n q) : turn (3*n) q = q := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.mul_succ, turn_three, ih]

theorem ss_L (n w) : ss n (L w) = L (ss n w) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [ss, ih, ss]

inductive Clean : Word → Phase → Word → Prop where
  | base : Clean (L (K w)) d (K (L w))
  | k : Clean w q x → Clean (K w) (spin q) (S x)
  | sd : Clean w d x → Clean (S w) d (K x)
  | sb : Clean w b x → Clean (L x) d y → Clean (S w) a (L y)

variable {w x y : Word} {q : Phase}

theorem Clean.left (p : Clean (L w) q x) : q = d ∨ q = a := by
  cases p <;> first | exact .inl rfl | exact .inr rfl

theorem Clean.manyK (m) (p : Clean (ks m w) q x) :
    ∃ r y, Clean w r y ∧ q = turn m r ∧ x = ss m y := by
  induction m generalizing q x with
  | zero => exact ⟨_, _, p, rfl, rfl⟩
  | succ m ih =>
    rw [ks] at p
    cases p with
    | k h =>
      obtain ⟨_, _, g, rfl, rfl⟩ := ih h
      exact ⟨_, _, g, rfl, rfl⟩

theorem Clean.manyS (m) (p : Clean (ss m w) d x) :
    ∃ z, Clean w d z ∧ x = ks m z := by
  induction m generalizing x with
  | zero => exact ⟨_, p, rfl⟩
  | succ m ih =>
    rw [ss] at p
    cases p with
    | sd h =>
      obtain ⟨_, g, rfl⟩ := ih h
      exact ⟨_, g, rfl⟩

theorem Clean.twoS (m) (p : Clean (ss (m+2) w) q x) : q = d := by
  rw [ss, ss] at p
  cases p with
  | sd => rfl
  | sb h => cases h

theorem Clean.forced (m) (p : Clean (ss m (L (K w))) q x) :
    q = d ∧ x = ks (m+1) (L w) := by
  induction m generalizing q x with
  | zero =>
    rw [ss] at p
    cases p
    exact ⟨rfl, rfl⟩
  | succ m ih =>
    rw [ss] at p
    cases p with
    | sd h =>
      obtain ⟨_, rfl⟩ := ih h
      exact ⟨rfl, rfl⟩
    | sb h => cases (ih h).1

/-- Count the leading zeros in pairs. In the odd case a stronger
restriction holds on the following run of K digits. -/
inductive Shape : Phase → Word → Prop where
  | even (h j v) : Shape (turn h d) (ss h (ks (j+1) (L v)))
  | odd (h k j v) :
      Shape (turn h a) (ss h (L (ks (3*k+2) (L (ks j (L v))))))

theorem Shape.k (h : Shape q x) : Shape (spin q) (S x) := by
  cases h with
  | even n j v => exact .even (n+1) j v
  | odd n k j v => exact .odd (n+1) k j v

theorem Shape.sd (h : Shape d x) : Shape d (K x) := by
  generalize he : d = q at h
  cases h with
  | even n j v =>
    rw [← he]
    cases n with
    | zero => exact .even 0 (j+1) v
    | succ n => exact .even 0 0 (L (ss n (ks (j+1) (L v))))
  | odd n k j v =>
    rw [← he, ss_L]
    exact .even 0 0 _

theorem turn_d_b {n} (e : turn n d = b) : ∃ k, n = 3*k+1 := by
  have r := Nat.mod_lt n (by decide : 0 < 3)
  have f := Nat.mod_add_div n 3
  have z : n = 3*(n/3) ∨ n = 3*(n/3)+1 ∨ n = 3*(n/3)+2 := by omega
  rcases z with h | h | h
  · rw [h, turn_mul] at e; cases e
  · exact ⟨_, h⟩
  · rw [h, turn, turn, turn_mul] at e; cases e

theorem turn_a_b {n} (e : turn n a = b) : ∃ k, n = 3*k+2 := by
  have r := Nat.mod_lt n (by decide : 0 < 3)
  have f := Nat.mod_add_div n 3
  have z : n = 3*(n/3) ∨ n = 3*(n/3)+1 ∨ n = 3*(n/3)+2 := by omega
  rcases z with h | h | h
  · rw [h, turn_mul] at e; cases e
  · rw [h, turn, turn_mul] at e; cases e
  · exact ⟨_, h⟩

/-- In the odd case the next scan would need a D return after
3k+2 turns of D or A, which give A and B respectively. -/
theorem oddBlocked (n k j v)
    (p : Clean (L (ss (n+2) (L (ks (3*k+2) (L (ks j (L v))))))) q x) :
    False := by
  rw [ss_L] at p
  change Clean (ss (n+3) (ks (3*k+2) (L (ks j (L v))))) q x at p
  obtain rfl := p.twoS (n+1)
  obtain ⟨_, g, _⟩ := p.manyS (n+3)
  obtain ⟨_, _, h, e, _⟩ := g.manyK (3*k+2)
  rw [turn, turn, turn_mul] at e
  rcases h.left with rfl | rfl <;> cases e

theorem Shape.afterB (h : Shape b x) (p : Clean (L x) q y) :
    q = d ∧ ∃ k j v, y = ks (3*k+2) (L (ks j (L v))) := by
  generalize he : b = r at h
  cases h with
  | even n j v =>
    obtain ⟨k, rfl⟩ := turn_d_b he.symm
    rw [← ss_L, ks] at p
    obtain ⟨e, hy⟩ := p.forced (3*k+1)
    exact ⟨e, k, j, v, hy⟩
  | odd n k j v =>
    obtain ⟨m, rfl⟩ := turn_a_b he.symm
    exact False.elim (oddBlocked _ _ _ _ p)

theorem Clean.shape (p : Clean w q x) : Shape q x := by
  induction p with
  | base => exact .even 0 0 _
  | k _ g => exact g.k
  | sd _ g => exact g.sd
  | sb _ h g _ =>
    obtain ⟨_, k, j, v, rfl⟩ := g.afterB h
    exact .odd 0 k j v

end Decidability.M4N2.Heavy.H29
