import Decidability.M4N2.Gliders.T19M7.Settlement.TriMinimal

/-!
# Appending the last nonzero trit and its zeros

An orbit of data returns on T19 lifts to either convention.
Each lifted step has exactly unit growth. A hit on the shorter
word forces the first departure from this growth rule.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Band

open W Result Joint Suffix

variable {x y z : W} {v u : Tri.Result} {m n j k : Nat}
  {p q w l s : Word} {P Q : Nat → Prop} {S T : Prop} {d : Option Nat}

open Budget

/-- Remainder after deleting the prefix. This is 1 0^j or 2 0^j. -/
def tail (n : Nat) := asc e n (i e)
def putTail (x : W) (n : Nat) := cat x (tail n)

theorem tail0 (n) : tail (2*n) = i (Block.zeros n e) :=
  Block.even_on_i _ _ _

theorem tail1 (n) : tail (2*n+1) = t (Block.zeros n e) := by
  change shift (tail (2*n))=_
  rw [tail0]; rfl

theorem size (n) : width (tail n) = n+2 := by
  rcases natCases n with ⟨j,rfl⟩|⟨j,rfl⟩
  · rw [tail0,width,width_zero,width]; omega
  · rw [tail1,width,width_zero,width]; omega

theorem total (x n) : width (putTail x n) = width x+n+2 := by
  rw [putTail,width_cat,size,Nat.add_assoc]

theorem next (b n : W) (j k : Nat) (a : n = tail j) :
    asc b k n = tail (j+k) := by
  subst n
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [asc,ih,← Nat.add_assoc]
    change jump b (tail (j+k))=shift (tail (j+k))
    rcases natCases (j+k) with ⟨l,d⟩|⟨l,d⟩
    · rw [d,tail0]; rfl
    · rw [d,tail1]; rfl

theorem transport (p : H x u) (d : u≠hit) (b : W) (j) :
    ∃ k, width x+1=score u+k ∧ EvalT (jump b) (putTail x j) (add u (tail (j+k))) := by
  obtain ⟨k,a,t⟩ := extend p d
  exact ⟨k,a,by rw [←next b _ _ _ (rfl : tail j = _)]; exact t _ _⟩

theorem split (x : W) :
    (∃ n, x=Block.zeros n e) ∨ ∃ u k, x=putTail u k := by
  induction x with
  | e => exact .inl ⟨0,rfl⟩
  | o x ih =>
    rcases ih with ⟨j,rfl⟩|⟨u,k,rfl⟩
    · exact .inl ⟨j+1,rfl⟩
    · exact .inr ⟨o u,k,rfl⟩
  | i x ih =>
    right
    rcases ih with ⟨j,rfl⟩|⟨u,k,rfl⟩
    · exact ⟨e,2*j,by rw [putTail,tail0]; rfl⟩
    · exact ⟨i u,k,rfl⟩
  | t x ih =>
    right
    rcases ih with ⟨j,rfl⟩|⟨u,k,rfl⟩
    · exact ⟨e,2*j+1,by rw [putTail,tail1]; rfl⟩
    · exact ⟨t u,k,rfl⟩

theorem end_loss (p : H (tail j) v) (d : v≠hit) :
    score v ≤ j+2 := by
  rcases natCases j with ⟨l,rfl⟩|⟨l,rfl⟩
  · rw [tail0] at p
    exact (d (p.unique (.oneEnd (Stack.zeros_hit l)))).elim
  · rw [tail1] at p
    rw [p.unique (.marker _),score,width,shift,Reverse.width_empty]; omega

theorem loss (h : H x hit) (p : H (putTail x j) v) (d : v≠hit) :
    score v ≤ width x+j+2 := by
  generalize he : hit=u at h
  induction h generalizing j v with
  | endWord => rw [width,Nat.zero_add]; exact end_loss p d
  | marker | zeroMore | oneExit => contradiction
  | @zeroEnd x h ih =>
    change H (o (putTail x j)) _ at p
    cases p with
    | zeroEnd => contradiction
    | @zeroMore _ z g =>
      have t := ih g (by simp) he
      have := shift_bound z
      have := shift_bound (shift z)
      rw [score] at t
      rw [score,width]; omega
    | @zeroExit _ z u g r =>
      have t := ih g (by simp) he
      obtain ⟨_,l,_⟩ := extend r d
      rw [score] at t; simp only [width] at l ⊢; omega
  | @oneEnd x h ih =>
    change H (i (putTail x j)) _ at p
    cases p with
    | oneEnd => contradiction
    | @oneExit _ z g =>
      have t := ih g (by simp) he
      have := shift_bound z
      rw [score] at t; rw [score,width,width]; omega
    | @oneMore _ z r g f =>
      have t := ih g (by simp) he
      have q : r≠hit := by rintro rfl; exact d rfl
      obtain ⟨_,l,_⟩ := extend f q
      rw [score] at t
      rw [turn_score q,width]; omega
  | @zeroExit x z u h _ _ ih =>
    obtain ⟨k,r,f⟩ := transport h (by simp) e j
    change H _ (exit (putTail z (j+k))) at f
    change H (o (putTail x j)) _ at p
    cases p with
    | zeroMore g | zeroEnd g => cases f.unique g
    | zeroExit g t =>
      cases f.unique g
      have := ih (j:=j+k) t d he
      rw [score] at r; change score v ≤ width z+2+(j+k)+2 at this; rw [width]; omega
  | @oneMore x z u h _ _ ih =>
    cases u <;> try contradiction
    obtain ⟨k,r,f⟩ := transport h (by simp) e j
    change H _ (nextW (putTail z (j+k))) at f
    change H (i (putTail x j)) _ at p
    cases p with
    | oneExit g | oneEnd g => cases f.unique g
    | @oneMore _ _ w g t =>
      cases f.unique g
      have q : w≠hit := by rintro rfl; exact d rfl
      have := ih (j:=j+k) t q rfl
      rw [score] at r; rw [turn_score q,width]; omega

theorem gain (h : H x hit) (p : EvalT (jump (i e)) (putTail x j) v) (d : v≠hit) :
    width x+j+3 < score v := by
  have t : tail j = Short.pad (j+1) := by
    rw [Short.pad,Nat.add_comm,asc_add]
    have t := next (i e) _ 0 j rfl
    rw [Nat.zero_add] at t
    exact t.symm
  rw [putTail,t] at p
  have := Short.beyond h p d
  omega

/-- The two machines may differ when the trit call on the prefix
hits. In that case no answer at the nominal score is possible. -/
def Edge (b : W) := b=e ∨ b=i e
def Nominal (b x : W) (v : Tri.Result) :=
  EvalT (jump b) x v ∧ score v=width x+1

variable {b : W}

theorem first (a : Edge b) (p : H x hit) : ¬ Nominal b (putTail x j) v := by
  rintro ⟨f,l⟩
  rw [total] at l
  have d : v≠hit := by rintro rfl; rw [score] at l; omega
  rcases a with rfl|rfl
  · have := loss p f d; omega
  · have := gain p f d; omega

theorem data (p : H x u) (d : u≠hit) (b : W) (j) :
    ∃ k, width x+1=score u+k ∧ Nominal b (putTail x j) (add u (tail (j+k))) := by
  obtain ⟨k,l,g⟩ := transport p d b j
  refine ⟨k,l,g,?_⟩
  rw [total]
  cases u with
  | hit => contradiction
  | nextW | exit => simp only [add,score,width_cat,size] at l ⊢; omega

theorem project (a : Edge b) (g : Nominal b (putTail x j) v) :
    ∃ u k, H x u ∧ u≠hit ∧ width x+1=score u+k ∧ v=add u (tail (j+k)) := by
  obtain ⟨u,t⟩ := solve x
  have d : u≠hit := by rintro rfl; exact first a t g
  obtain ⟨k,l,f⟩ := data t d b j
  exact ⟨_,_,t,d,l,g.1.unique f.1⟩

theorem hit_iff (a : Edge b) (x j) :
    H x hit ↔ ¬∃ v, Nominal b (putTail x j) v := by
  constructor
  · rintro p ⟨_,g⟩; exact first a p g
  · intro h
    obtain ⟨v,f⟩ := solve x
    by_cases d : v=hit
    · rwa [←d]
    obtain ⟨_,_,p⟩ := data f d b j
    exact (h ⟨_,p⟩).elim

open Reverse
def Straight (b x y : W) := Nominal b x (nextW y)

theorem lift_path (p : Route Takes n x y) (b : W) (j) :
    ∃ k, width x+n=width y+k ∧ Route (Straight b) n (putTail x j) (putTail y (j+k)) := by
  induction p generalizing j with
  | done => exact ⟨0,rfl,.done _⟩
  | more d _ ih =>
    obtain ⟨k,r,h⟩ := data d (by simp) b j
    obtain ⟨m,l,g⟩ := ih (j+k)
    rw [score] at r
    exact ⟨k+m,by omega,by rw [←Nat.add_assoc j]; exact .more h g⟩

theorem down_path (a : Edge b) (p : Route (Straight b) n (putTail x j) z) :
    ∃ y k, width x+n=width y+k ∧ Route Takes n x y ∧ z=putTail y (j+k) := by
  induction n generalizing x j with
  | zero => exact ⟨_,0,rfl,.done _,p.zero.symm⟩
  | succ n ih =>
    obtain ⟨v,d,t⟩ := p.first
    obtain ⟨u,k,c,_,l,f⟩ := project a d
    cases u with
    | exit | hit => contradiction
    | nextW y =>
      rw [score] at l
      cases f
      obtain ⟨w,m,h,g,r⟩ := ih (x:=y) (j:=j+k) t
      exact ⟨_,k+m,by omega,.more c g,by rwa [←Nat.add_assoc j]⟩

theorem paths_iff (a : Edge b) (n x j) :
    (∃ z, Route (Straight b) n (putTail x j) z) ↔ ∃ y, Route Takes n x y := by
  constructor
  · rintro ⟨_,p⟩
    obtain ⟨_,_,_,t,_⟩ := down_path a p
    exact ⟨_,t⟩
  · rintro ⟨_,p⟩
    obtain ⟨_,_,t⟩ := lift_path p b j
    exact ⟨_,t⟩

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Band
