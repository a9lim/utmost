import Decidability.M4N2.Gliders.T19M7.Control.T19Live

/-!
# A single arithmetic recursion for the rightward T19 scan

A positive input encodes its low bit first, with an offset of one.
The only recursive operations on outputs are doubling and composition.
The self-calls at 1 and 20 can optionally be recognized as stops.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Double

open Utmost

def c : Word → Nat
  | [] => 1
  | a :: w => if a = I then 2*c w else 2*c w - 1

@[simp] theorem ci (w) : c (I :: w) = 2*c w := by simp [c]
@[simp] theorem co (w) : c (O :: w) = 2*c w - 1 := by simp [c,O,I]
@[simp] theorem ce : c [] = 1 := rfl
theorem pos (w) : 0 < c w := by
  induction w with
  | nil => decide
  | cons a w ih => rcases bit a with rfl | rfl <;> simp only [ci,co] <;> omega

/-- Positive numbers with even 2-adic valuation. -/
inductive E : Nat → Prop where
  | odd (k) : E (2*k+1)
  | four {n} : E n → E (4*n)

def twice (n : Nat) := 2*n
inductive A : Nat → Option Nat → Prop where
  | one : A 1 none
  | wall : A 20 none
  | half {n u} : A (n+1) u → A (2*n+1) (u.map twice)
  | base {n} : E n → A (2*n) (some (4*n+1))
  | stop {n} : E n → A n none → A (4*n) none
  | pair {n x u} : E n → A n (some x) → A x u → A (4*n) (u.map twice)

variable {n m k i j r s : Nat} {b : Option Word} {w v x y z u : Word}

theorem E.odd' (h : 0 < n) : E (2*n-1) := by
  rw [show 2*n-1 = 2*(n-1)+1 by omega]
  exact .odd _

theorem E.noDouble (e : E n) : ¬ E (2*n) := by
  induction e with
  | odd k =>
    intro d
    generalize t : 2*(2*k+1) = m at d
    cases d <;> omega
  | @four n e ih =>
    intro d
    generalize t : 2*(4*n) = m at d
    cases d with
    | odd => omega
    | @four a v => exact ih ((show a = 2*n by omega) ▸ v)

theorem ei (h : E (c w)) (r : Nat) : E (c (put I (2*r) w)) := by
  induction r with
  | zero => exact h
  | succ r ih =>
    rw [Nat.mul_succ]
    change E (c (I :: I :: _))
    rw [ci,ci,show ∀ x : Nat, 2*(2*x)=4*x by intro; omega]
    exact .four ih

theorem eo (w) : E (c (O :: w)) := by rw [co]; exact E.odd' (pos _)

theorem ev (r : Nat) (w : Word) :
    c (even r w) = 4*c (put I (2*r) (O :: w))+1 := by
  induction r with
  | zero =>
    change c (O :: O :: I :: w) = 4*c (O :: w)+1
    rw [co,co,ci,co]
    have := pos w
    omega
  | succ r ih =>
    rw [Nat.mul_succ]
    change c (O :: O :: even r w) = 4*c (I :: I :: put I (2*r) (O :: w))+1
    rw [co,co,ih,ci,ci]
    omega

theorem ev_end (r : Nat) :
    c (even r []) = 4*c (put I (2*r) [])+1 := by
  rw [ev]
  have h : ∀ i, c (put I i [O]) = c (put I i []) := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih => rw [put,put,ci,ci,ih]
  rw [h]

theorem zeros (n) : c (put O n []) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [put,co,ih]

theorem A.space (a : A (2*c w) (b.map c)) (s : Nat) :
    A (c (put O s (I :: w))) (b.map fun y => c (put I s y)) := by
  induction s with
  | zero => rw [put,ci]; exact a
  | succ s ih =>
    let v := put O s (I :: w)
    have p : 0 < c v := pos _
    have t : A (c v - 1 + 1) _ := (show c v = c v - 1 + 1 by omega) ▸ ih
    rw [put,co,show 2*c v - 1 = 2*(c v - 1)+1 by omega]
    have f := A.half t
    cases b <;> simp only [put,Option.map,ci] at f ⊢ <;> exact f

theorem A.stopMore (a : A (c w) none) (d : E (c w)) (r : Nat) :
    A (c (put I (2*r) w)) none := by
  induction r with
  | zero => exact a
  | succ r ih =>
    rw [Nat.mul_succ]
    change A (c (I :: I :: _)) _
    rw [ci,ci,show ∀ x : Nat, 2*(2*x)=4*x by intro; omega]
    exact .stop (ei d _) ih

def Out (w : Word) (b : Option Word) := A (2*c w) (b.map c)
def Chain (r : Nat) (x : Word) (b : Option Word) :=
  ∀ v, E (c v) → A (c v) (some (2*c x)) →
    A (c (put I (2*r) v)) (b.map fun z => 2*c z)

theorem twiceCode (w) : c (I :: I :: w) = 4*c w := by rw [ci,ci]; omega

theorem Out.enter (a : Out w (some x)) (d : E (c v)) (p : A (c v) (some (2*c w))) :
    A (c (I :: I :: v)) (some (2*c x)) := by
  rw [twiceCode]
  exact A.pair d p (show A _ (some (c x)) from a)

theorem stopChain (w) (d : E (c w)) (a : A (c w) none) (r) :
    Out (put I (2*r) (I :: w)) none := by
  have g := a.stopMore d (r+1)
  rw [Nat.mul_succ] at g
  rw [Out,put_end,← ci]
  exact g

theorem forward (h : J w b) : Out w b := by
  refine J.rec (motive_1 := fun w b _ => Out w b)
    (motive_2 := fun n x b _ => Chain n x b) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  · intro r
    rw [Out,Option.map,ev_end]
    exact .base (ei (w := []) (.odd 0) _)
  · intro r t
    rw [Out,Option.map,ev]
    exact .base (ei (eo _) _)
  · intro r s
    apply stopChain
    · rw [zeros]; exact .odd 0
    · rw [zeros]; exact .one
  · exact .wall
  · intro v r s _ a
    apply stopChain _ (eo _)
    exact A.space a (s+1)
  · intro v y z r s _ _ a g
    have d := g (put O (s+1) (I :: v)) (eo _) (A.space a (s+1))
    rw [Nat.mul_succ] at d
    rw [Out,arg,chunk,put_end,← ci]
    cases z <;> simp only [Option.map,ci] at d ⊢ <;> exact d
  · intro x v _ p
    exact p
  · intro x n _ a v e p
    rw [Nat.mul_succ,put_add]
    apply A.stopMore _ (ei e 1)
    change A (c (I :: I :: v)) none
    rw [twiceCode]
    exact .pair e p (show A _ none from a)
  · intro x y z n _ _ a g v e p
    rw [Nat.mul_succ,put_add]
    exact g _ (ei e 1) (a.enter e p)

inductive K : Word → Option Word → Prop where
  | nil : K [] none
  | zero {x : Word} {b : Option Word} : K x b → K (O :: x) (b.map (List.cons I))
  | one {x : Word} {b : Option Word} : J x b → K (I :: x) b

theorem K.read (a : K (I :: w) b) : J w b := by cases a; assumption

theorem firstOdd (p : c w = 2*n+1) :
    (w = [] ∧ n = 0) ∨ ∃ u, w = O :: u ∧ c u = n+1 := by
  cases w with
  | nil => exact .inl ⟨rfl,by rw [ce] at p; omega⟩
  | cons a w =>
    have := pos w
    rcases bit a with rfl | rfl
    · rw [co] at p; exact .inr ⟨w,rfl,by omega⟩
    · rw [ci] at p; exfalso; omega

theorem firstEven (p : c w = 2*n) : ∃ v, w = I :: v ∧ c v = n := by
  cases w with
  | nil => rw [ce] at p; exfalso; omega
  | cons a w =>
    have := pos w
    rcases bit a with rfl | rfl
    · rw [co] at p; exfalso; omega
    · rw [ci] at p; exact ⟨w,rfl,by omega⟩

theorem eq_one (p : c w = 1) : ∃ i, w = put O i [] := by
  induction w with
  | nil => exact ⟨0,rfl⟩
  | cons a w ih =>
    have := pos w
    rcases bit a with rfl | rfl
    · rw [co] at p
      obtain ⟨i,rfl⟩ := ih (by omega)
      exact ⟨i+1,rfl⟩
    · rw [ci] at p; exfalso; omega

theorem ending (p : c w = 1) : K w none := by
  obtain ⟨i,rfl⟩ := eq_one p
  induction i with
  | zero => exact .nil
  | succ i ih => exact K.zero (ih (zeros i))

theorem wallZeros (i) : J (chunk 2 (put O i [])) none := by
  induction i with
  | zero => exact .wall
  | succ i ih =>
    exact .call 0 1 (J.zero 0 _) (.halt 0 ih)

theorem atWall (p : c w = 20) : K w none := by
  obtain ⟨w,rfl,g⟩ := firstEven (n := 10) p
  obtain ⟨w,rfl,h⟩ := firstEven (n := 5) g
  obtain ⟨w,rfl,z⟩ := (firstOdd (n := 2) h).resolve_left (by simp)
  obtain ⟨w,rfl,t⟩ := (firstOdd (n := 1) z).resolve_left (by simp)
  obtain ⟨w,rfl,p1⟩ := firstEven (n := 1) t
  obtain ⟨i,rfl⟩ := eq_one p1
  exact K.one (wallZeros _)

theorem shape (h : E (c w)) :
    (∃ i, w = put I (2*i) []) ∨ ∃ i v, w = put I (2*i) (O :: v) := by
  generalize f : c w = n at h
  induction h generalizing w with
  | odd k =>
    rcases firstOdd f with ⟨rfl,_⟩ | ⟨v,rfl,_⟩
    · exact .inl ⟨0,rfl⟩
    · exact .inr ⟨0,v,rfl⟩
  | @four n h ih =>
    obtain ⟨u,rfl,g⟩ := firstEven (n := 2*n) (w := w) (by omega)
    obtain ⟨v,rfl,g2⟩ := firstEven (n := n) g
    rcases ih g2 with ⟨i,rfl⟩ | ⟨i,v,rfl⟩
    · exact .inl ⟨i+1,by rw [Nat.mul_succ]; rfl⟩
    · exact .inr ⟨i+1,v,by rw [Nat.mul_succ]; rfl⟩

theorem K.pull (h : K w b) :
    (∃ i, w = put O i [] ∧ b = none) ∨
    ∃ i v d, w = put O i (I :: v) ∧ J v d ∧ b = d.map (put I i) := by
  induction h with
  | nil => exact .inl ⟨0,rfl,rfl⟩
  | @one x b p => exact .inr ⟨0,x,b,rfl,p,by cases b <;> rfl⟩
  | zero _ ih =>
    rcases ih with ⟨i,rfl,rfl⟩ | ⟨i,v,d,rfl,p,rfl⟩
    · exact .inl ⟨i+1,rfl,rfl⟩
    · exact .inr ⟨i+1,v,d,rfl,p,by cases d <;> rfl⟩

theorem K.stop (h : K w none) : J (I :: w) none := by
  rcases h.pull with ⟨i,rfl,_⟩ | ⟨i,v,d,rfl,p,f⟩
  · exact .last 0 i
  cases d with
  | some => contradiction
  | none =>
    cases i with
    | zero => exact p.raise
    | succ i => exact .inner 0 i p

theorem snoc (p : J w (some x)) (e : E (c (I :: w))) (g : K x b) :
    J (I :: I :: w) (b.map (List.cons I)) := by
  generalize fx : some x = res at p
  cases p with
  | eof => exact ((ei (w := []) (.odd 0) _).noDouble (by rw [ci] at e; exact e)).elim
  | zero => exact ((ei (eo _) _).noDouble (by rw [ci] at e; exact e)).elim
  | last | wall | inner => contradiction
  | @call v y b' r s a h =>
    cases b' with
    | none => contradiction
    | some j =>
      cases fx
      have d := J.call (r+1) s a (h.snoc g.read)
      rw [arg,Nat.mul_succ] at d
      exact d

theorem K.twice (h : K w (some x)) (e : E (c w)) (g : K x b) :
    J (I :: w) (b.map (List.cons I)) := by
  rcases h.pull with ⟨_,_,u⟩ | ⟨i,v,d,rfl,p,f⟩
  · contradiction
  cases d with
  | none => contradiction
  | some y =>
    cases f
    cases i with
    | zero => exact snoc p e g
    | succ i =>
      have a : Many 1 (put I i y) b := (Many.nil _).snoc g.read
      exact .call 0 i p a

theorem one_only {z : Option Nat} (h : A 1 z) : z = none := by
  generalize e : 1 = k at h
  induction h with
  | one => rfl
  | half _ ih =>
    rw [ih (by omega)]
    rfl
  | wall | base | stop | pair => omega

theorem backward {z : Option Nat} (h : A n z) (p : c w = n) :
    ∃ b, K w b ∧ b.map c = z := by
  induction h generalizing w with
  | one => exact ⟨_,ending p,rfl⟩
  | wall => exact ⟨_,atWall p,rfl⟩
  | @half n u h ih =>
    rcases firstOdd p with ⟨rfl,rfl⟩ | ⟨v,rfl,t⟩
    · rw [one_only h]
      exact ⟨_,.nil,rfl⟩
    obtain ⟨b,a,rfl⟩ := ih t
    exact ⟨_,K.zero a,by cases b <;> simp only [Option.map,ci,twice]⟩
  | @base n e =>
    obtain ⟨v,rfl,rfl⟩ := firstEven p
    rcases shape e with ⟨i,rfl⟩ | ⟨i,v,rfl⟩
    · exact ⟨_,K.one (.eof i),congrArg some (ev_end i)⟩
    · exact ⟨_,K.one (.zero i _),congrArg some (ev i _)⟩
  | @stop n e _ ih =>
    obtain ⟨u,rfl,g⟩ := firstEven (n := 2*n) (w := w) (by omega)
    obtain ⟨v,rfl,g2⟩ := firstEven g
    obtain ⟨b,hb,d⟩ := ih g2
    cases b with
    | none => exact ⟨_,K.one hb.stop,rfl⟩
    | some => contradiction
  | @pair n x u e _ _ left right =>
    obtain ⟨w,rfl,g⟩ := firstEven (n := 2*n) (w := w) (by omega)
    obtain ⟨v,rfl,g2⟩ := firstEven g
    obtain ⟨b,hb,d⟩ := left g2
    cases b with
    | none => contradiction
    | some y =>
      obtain ⟨a,ha,rfl⟩ := right (show c y = x from Option.some.inj d)
      exact ⟨_,K.one (hb.twice (g2.symm ▸ e) ha),
        by cases a <;> simp only [Option.map,ci,twice]⟩

theorem scan {z : Option Nat} (w : Word) :
    A (2*c w) z ↔ ∃ b, J w b ∧ b.map c = z := by
  constructor
  · intro a
    obtain ⟨b,hb,d⟩ := backward a (ci w)
    exact ⟨_,hb.read,d⟩
  · rintro ⟨b,hb,rfl⟩
    exact forward hb

theorem returns (w) : (∃ n, A (2*c w) (some n)) ↔ Live.Success w := by
  constructor
  · rintro ⟨n,h⟩
    obtain ⟨b,hb,d⟩ := (scan w).mp h
    cases b with
    | none => contradiction
    | some x => exact ⟨x,hb⟩
  · rintro ⟨x,hx⟩
    exact ⟨c x,forward hx⟩

theorem K.code (h : K w b) : A (c w) (b.map c) := by
  rcases h.pull with ⟨i,rfl,rfl⟩ | ⟨i,v,d,rfl,p,rfl⟩
  · rw [zeros]
    exact .one
  · rw [Option.map_map]
    exact A.space (forward p) i

theorem ok (w) : (∃ i, A (c w) (some i)) ↔ ∃ y, K w (some y) := by
  constructor
  · rintro ⟨i,t⟩
    obtain ⟨b,hb,d⟩ := backward t (w := w) rfl
    cases b with
    | none => contradiction
    | some x => exact ⟨x,hb⟩
  · rintro ⟨x,hx⟩
    exact ⟨c x,hx.code⟩

def bits : Nat → Nat → Word
  | 0, _ => []
  | k+1, n => if n = 0 then [] else (if n % 2 = 1 then I else O) :: bits k (n/2)

theorem read_bits (h : n ≤ k) : c (bits k n) = n+1 := by
  induction k generalizing n with
  | zero => rw [show n = 0 by omega]; rfl
  | succ k ih =>
    rw [bits]
    split
    · subst n; rfl
    · split <;> simp only [ci,co,ih (show n/2 ≤ k by omega)] <;> omega

def rep (n) := bits (n-1) (n-1)

theorem rep_ok (p : 0 < n) : c (rep n) = n := by
  rw [rep,read_bits (Nat.le_refl _)]
  omega

def TotalA := ∀ n : Nat, 0 < n → ∃ z, A n z

theorem total : TotalA ↔ TotalJ := by
  constructor
  · intro a w
    obtain ⟨z,t⟩ := a (2*c w) (by have := pos w; omega)
    obtain ⟨b,h,_⟩ := (scan w).mp t
    exact ⟨_,h⟩
  · intro p n h
    rw [← rep_ok h]
    suffices ∀ w, ∃ b, K w b by
      obtain ⟨_,g⟩ := this (rep n)
      exact ⟨_,g.code⟩
    intro w
    induction w with
    | nil => exact ⟨_,.nil⟩
    | cons a w ih =>
      rcases bit a with rfl | rfl
      · obtain ⟨_,g⟩ := ih
        exact ⟨_,.zero g⟩
      · obtain ⟨_,g⟩ := p w
        exact ⟨_,.one g⟩

def Oracle (f : Nat → Bool) := ∀ n : Nat, 0 < n → (f n = true ↔ ∃ z, A n (some z))

theorem checks {f : Nat → Bool} (h : Oracle f) :
    Live.Checks fun w => f (2*c w) :=
  fun w => (h _ (by have := pos w; omega)).trans (returns w)

def test (f : Word → Bool) : Word → Bool
  | [] => false
  | a :: w => if a = I then f w else test f w

theorem test_ok {f} (h : Live.Checks f) (w) : test f w = true ↔ ∃ y, K w (some y) := by
  induction w with
  | nil =>
    constructor
    · intro v; contradiction
    · rintro ⟨_,a⟩; cases a
  | cons a w ih =>
    rcases bit a with rfl | rfl
    · rw [test,if_neg (by decide),ih]
      constructor
      · rintro ⟨y,e⟩; exact ⟨I::y,K.zero e⟩
      · rintro ⟨y,e⟩
        generalize t : some y = b at e
        cases e with
        | @zero _ b d =>
          cases b with
          | none => contradiction
          | some => exact ⟨_,d⟩
    · rw [test,if_pos rfl,h]
      constructor
      · rintro ⟨_,g⟩; exact ⟨_,.one g⟩
      · rintro ⟨_,g⟩; exact ⟨_,g.read⟩

theorem of_decided {d} (h : MachineDecidedBy Live.T19Machine d) :
    Oracle (fun n => test (Live.fromMachine d) (rep n)) := by
  intro n p
  rw [test_ok (Live.checks_of_decided h),← ok,rep_ok p]

theorem decided {f} (h : Oracle f) :
    MachineDecidedBy Live.T19Machine (Live.decider (checks h)) :=
  Live.decided (checks h)

end Decidability.M4N2.Gliders.Scan.T19.Power.Double
