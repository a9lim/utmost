import Upstream.Parity.Rows

/-!
# Four consecutive passes through a row

Let p be the phase at one column on pass one, u the old row length
modulo two, i the parity of the signals strictly before the column,
and t the total signal parity. At that column we see

    p, p xor u, p xor i, p xor i xor u xor t.

Only pass three creates extra packets. The four phases determine i
and t at every column independently, and the next row starts in its
original phase. The proofs below compose rectangles of this diagram
horizontally before running a full row vertically.
-/

-- The compiler selects the queue locally. See Encoding.lean.
set_option linter.concreteInstances false

namespace Upstream.Parity

variable [fmt : Mode]

open List Utmost
open UTMs.Binary13 (Cell Face Rule plain)

abbrev Wires (E : Type) := Option E × Option E
def idle {E : Type} : Wires E := (none,none)

variable {A E : Type} {f : Rule A E} (D : Hardware f)

/-- The input and output wires are used in passes two and four. -/
structure Four (t i j : Bool) (a b : Wires E) (x y : Row A E) : Prop where
  diff : ∀ p, advanceBy (p ^^ i) y.length = (advanceBy p x.length ^^ j)
  run : ∀ p u, ∃ l m n : Row A E, l.length = x.length ∧ m.length = x.length ∧
    n.length = y.length ∧ Pass D p none x none l ∧ Pass D (p ^^ u) a.1 l b.1 m ∧
    Pass D (p ^^ i) none m none n ∧ Pass D (p ^^ i ^^ u ^^ t) a.2 n b.2 y

namespace Four

variable {D} {t i j k : Bool} {a b c : Wires E} {x y z w : Row A E}

theorem nil : Four D t i i a a [] [] where
  diff p := by simp
  run p u := ⟨[],[],[],rfl,rfl,rfl,.nil,.nil,.nil,.nil⟩

theorem append (h : Four D t i j a b x y) (g : Four D t j k b c z w) :
    Four D t i k a c (x ++ z) (y ++ w) where
  diff p := by rw [length_append,length_append,by_add,by_add,h.diff,g.diff]
  run p u := by
    obtain ⟨l,m,n,hl,hm,hn,h₀,h₁,h₂,h₃⟩ := h.run p u
    obtain ⟨l',m',n',hl',hm',hn',g₀,g₁,g₂,g₃⟩ := g.run (advanceBy p x.length) u
    refine ⟨l ++ l',m ++ m',n ++ n',by simp [hl,hl'],by simp [hm,hm'],by simp [hn,hn'],
      h₀.append ?_,h₁.append ?_,h₂.append ?_,h₃.append ?_⟩
    · rwa [hl]
    · rwa [hm,by_xor]
    · rwa [hn,h.diff]
    · rwa [by_xor,by_xor,h.diff]

theorem one {x y : Cell A E}
    (h : ∀ p u, ∃ l m n : Cell A E, Pass D p none [x] none [l] ∧
      Pass D (p ^^ u) a.1 [l] b.1 [m] ∧ Pass D (p ^^ i) none [m] none [n] ∧
      Pass D (p ^^ i ^^ u ^^ t) a.2 [n] b.2 [y]) : Four D t i i a b [x] [y] where
  diff p := by rw [by_xor]; rfl
  run p u := by
    obtain ⟨l,m,n,h⟩ := h p u
    exact ⟨[l],[m],[n],rfl,rfl,rfl,h⟩

theorem many {x y : Cell A E} (h : Four D t i i a a [x] [y]) (n : ℕ) :
    Four D t i i a a (replicate n x) (replicate n y) := by
  induction n with
  | zero => exact nil
  | succ n ih =>
    rw [replicate_succ,replicate_succ]
    exact h.append ih

theorem same (x : Face A) (hn : ∀ p, f x p none = plain x)
    (hi : ∀ p, f x p a.1 = plain x) (ho : ∀ p, f x p a.2 = plain x) :
    Four D t i i a a [plain x] [plain x] := by
  apply one
  intro p u
  have hs (p : Bool) (e : Option E) (h : f x p e = plain x) :
      Pass D p e [plain x] e [plain x] := by
    simpa only [h] using Pass.plain (D := D) (p := p) (i := e) x
  exact ⟨_,_,_,hs _ _ (hn _),hs _ _ (hi _),hs _ _ (hn _),hs _ _ (ho _)⟩

/-- A row of blanks opened by the first wire. The second wire decides
which kind of spare to produce. -/
theorem boost (y : Cell A E)
    (hn : ∀ p, f .blank p none = plain .blank)
    (hi : ∀ p, f .blank p a.1 = .grow)
    (ho : ∀ p, f .blank p a.2 = plain .blank)
    (hy : ∀ p, f .pad p a.2 = y) :
    Four D t i (!i) a a (replicate D.r (plain .blank)) (replicate D.r (plain .blank) ++ [y]) where
  diff p := by
    rw [length_append,length_replicate,length_cons,length_nil,by_succ,by_even _ D.evenR,
      by_even _ D.evenR]
    cases p <;> cases i <;> rfl
  run p u := by
    refine ⟨replicate D.r (plain .blank),replicate D.r .grow,
      replicate D.r (plain .blank) ++ [plain .pad],rfl,by simp,by simp,
      Pass.many _ _ hn _,Pass.many _ _ hi _,Pass.train,?_⟩
    apply (Pass.many _ _ ho _).append
    simpa only [hy] using Pass.plain (D := D) (p := advanceBy (p ^^ i ^^ u ^^ t)
      (replicate D.r (plain .blank : Cell A E)).length) (i := a.2) .pad

theorem complete (h : Four D t false t idle idle x y) (hx : x ≠ []) (hy : y ≠ []) (p : Bool) :
    Opt.Reaches₁ tick (Ready D p x) (Ready D p y) := by
  obtain ⟨l,m,n,hl,hm,hn,h₀,h₁,h₂,h₃⟩ := h.run p (advanceBy false x.length)
  have he : advanceBy p y.length = (advanceBy p x.length ^^ t) := by
    simpa only [Bool.xor_false] using h.diff p
  have hu : 0 < x.length := length_pos_of_ne_nil hx
  have hv : 0 < y.length := length_pos_of_ne_nil hy
  have h₀' := h₀.run hx
  rw [hl] at h₀'
  have h₁' := h₁.run (by intro h; rw [h] at hl; simp_all)
  rw [hm,← by_base,by_twice] at h₁'
  have h₂' := h₂.run (by intro h; rw [h] at hm; simp_all)
  rw [hn,Bool.xor_false] at h₂'
  have h₃' := h₃.run (by intro h; rw [h] at hn; simp_all)
  rw [Bool.xor_false,← by_base,← he,by_twice] at h₃'
  exact ((h₀'.trans h₁').trans h₂').trans h₃'

end Four

end Upstream.Parity
