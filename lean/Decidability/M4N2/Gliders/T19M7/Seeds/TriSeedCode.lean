import Decidability.M4N2.Gliders.T19M7.Seeds.TriSeedAll

/-!
# A single high bit gives an exact arithmetic interpreter for T19 trits

Write a 1 followed by 11, 00 or 001 for each trit, most significant
bit first. Append 00. This input always has zero M7 return. With one
additional high bit, its positive answers encode the full T19 result.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Seed

open Double Double.Seven Lap
variable {m n j k a b d r s p q z : Nat}
local notation "F" => Double.Seven.B

open W Suffix
variable {x y : W} {w u : Word}

def pack : W → Nat → Nat
 | e, v => v
 | o x, v => pack x (4*v+3)
 | i x, v => pack x (4*v)
 | t x, v => pack x (8*v+1)

def code (x : W) := 4*pack x 1

theorem pack_cat (x y v) : pack (cat x y) v=pack y (pack x v) := by
  induction x generalizing v <;> simp only [cat,pack, *]

theorem pack_len (l : 2^k≤n) (u : n<2^(k+1)) (x) :
    2^(k+width x)≤pack x n ∧ pack x n<2^(k+width x+1) := by
  induction x generalizing k n with
  | e => exact ⟨l,u⟩
  | o x ih | i x ih =>
    rw [width,show k+(width x+2)=k+2+width x by omega,pack]
    exact ih (by rw [Nat.pow_add]; omega)
      (by rw [show k+2+1=k+1+2 by omega,Nat.pow_add]; omega)
  | t x ih =>
    rw [width,show k+(width x+3)=k+3+width x by omega,pack]
    exact ih (by rw [Nat.pow_add]; omega)
      (by rw [show k+3+1=k+1+3 by omega,Nat.pow_add]; omega)

theorem code_len (x) :
    2^(width x+2)≤code x ∧ code x<2^(width x+3) := by
  have t := pack_len (k:=0) (n:=1) (by decide) (by decide) x
  rw [Nat.zero_add] at t
  rw [code,Nat.pow_add,Nat.pow_add,Nat.pow_succ] at *
  constructor <;> omega

structure Closed (n : Nat) : Prop where
  eligible : E n
  off : F n=0

theorem Closed.one : Closed 1 := ⟨(pure 0).1,(pure 0).2⟩

theorem Closed.odd (h : Closed n) : Closed (2*n+1) :=
  ⟨.odd _,by rw [Double.Seven.odd,h.off]⟩

theorem Closed.four (h : Closed n) : Closed (4*n) :=
  ⟨h.eligible.four,by rw [Double.Seven.nested h.eligible,h.off,Double.Seven.zero]⟩

theorem Closed.pack (h : Closed n) (x) : Closed (Seed.pack x n) := by
  induction x generalizing n with
  | e => exact h
  | o x ih => exact ih ((show 2*(2*n+1)+1=4*n+3 by omega) ▸ h.odd.odd)
  | i x ih => exact ih h.four
  | t x ih => exact ih ((show 2*(4*n)+1=8*n+1 by omega) ▸ h.four.odd)

theorem closed (x) : Closed (code x) := (Closed.one.pack x).four

theorem unodd (h : OpenTop (2*n+1) p s) :
    ∃ q r, OpenTop n q r ∧ p=1-q ∧ s=2*r := by
  generalize he : 2*n+1=j at h
  cases h with
  | @odd m _ _ t =>
    cases (show n=m by omega)
    exact ⟨_,_,t,rfl,rfl⟩
  | _ => exfalso; omega

theorem unfour (d : Closed n) (h : OpenTop (4*n) p s) :
    ∃ r a, OpenTop n p r ∧ Gives r a ∧ s=2*a := by
  generalize he : 4*n=j at h
  cases h with
  | @passed m _ _ _ a =>
    cases (show n=m by omega)
    rw [d.off] at a; contradiction
  | @direct m _ _ _ _ t g =>
    cases (show n=m by omega)
    exact ⟨_,_,t,g,rfl⟩
  | _ => have := d.eligible.pos; exfalso; omega

def Phase (n k : Nat) := ∀ p s, OpenTop n p s → p=k%2

theorem Phase.one : Phase 1 0 := by
  intro p s h
  exact (h.unique (.odd .zero)).1

theorem Phase.odd (h : Phase n k) : Phase (2*n+1) (k+1) := by
  intro p s g
  obtain ⟨_,_,t,rfl,rfl⟩ := unodd g
  rw [h _ _ t]; omega

theorem Phase.four (h : Phase n k) (d : Closed n) : Phase (4*n) (k+2) := by
  intro p s g
  obtain ⟨_,_,t,_,_⟩ := unfour d g
  rw [h _ _ t]; omega

theorem Phase.pack (h : Phase n k) (d : Closed n) (x) :
    Phase (Seed.pack x n) (k+width x) := by
  induction x generalizing n k with
  | e => exact h
  | o x ih =>
    rw [Seed.pack,width,show k+(width x+2)=k+2+width x by omega,
      show 4*n+3=2*(2*n+1)+1 by omega]
    exact ih h.odd.odd d.odd.odd
  | i x ih =>
    rw [Seed.pack,width,show k+(width x+2)=k+2+width x by omega]
    exact ih (h.four d) d.four
  | t x ih =>
    rw [Seed.pack,width,show k+(width x+3)=k+3+width x by omega,
      show 8*n+1=2*(4*n)+1 by omega]
    exact ih (h.four d).odd d.four.odd

theorem phase (x) : Phase (code x) (width x) := by
  intro p s h
  have t := (Phase.one.pack .one x).four (Closed.one.pack x) _ _ h
  omega

def Eval (n a : Nat) := ∃ p s, OpenTop n p s ∧ Gives s a

theorem Eval.unique (h : Eval n a) (g : Eval n b) : a=b := by
  obtain ⟨_,_,u,f⟩ := h
  obtain ⟨_,_,v,t⟩ := g
  obtain ⟨rfl,rfl⟩ := u.unique v
  exact uniqueA f t

theorem initial : Eval 1 5 := ⟨_,_,.odd .zero,.base (.odd 0)⟩

theorem Eval.top (d : Closed n) (h : Eval n a) : ∃ p, OpenTop (4*n) p (2*a) := by
  obtain ⟨_,_,t,g⟩ := h
  exact ⟨_,.direct d.eligible t g⟩

theorem out_one (d : Closed n) :
    Eval (4*n) b ↔ ∃ a, Eval n a ∧ Gives (2*a) b := by
  constructor
  · rintro ⟨p,s,h,g⟩
    obtain ⟨_,_,t,f,rfl⟩ := unfour d h
    exact ⟨_,⟨_,_,t,f⟩,g⟩
  · rintro ⟨_,h,g⟩
    obtain ⟨_,t⟩ := Eval.top d h
    exact ⟨_,_,t,g⟩

theorem out_two (d : Closed n) :
    Eval (8*n+1) b ↔ ∃ a, Eval n a ∧ Gives (4*a) b := by
  rw [show 8*n+1=2*(4*n)+1 by omega]
  constructor
  · rintro ⟨p,s,h,g⟩
    obtain ⟨_,_,t,rfl,rfl⟩ := unodd h
    obtain ⟨_,a,u,f,rfl⟩ := unfour d t
    rw [show 2*(2*a)=4*a by omega] at g
    exact ⟨_,⟨_,_,u,f⟩,g⟩
  · rintro ⟨a,h,g⟩
    obtain ⟨_,t⟩ := Eval.top d h
    rw [show 4*a=2*(2*a) by omega] at g
    exact ⟨_,_,.odd t,g⟩

def ZeroAction (a b : Nat) :=
  if a%2=0 then ∃ m, Gives a m ∧ b=2*m else b=4*a-3

theorem zero_move (p : 0<s) :
    Gives (4*s) b ↔ ∃ a, Gives s a ∧ ZeroAction a b := by
  rcases E.full p with d|⟨j,rfl,d⟩
  · rw [pair_iff d]
    constructor
    · rintro ⟨a,m,h,g,rfl⟩
      exact ⟨_,h,by rw [ZeroAction,if_pos (Stack.even_answer d h)]; exact ⟨_,g,rfl⟩⟩
    · rintro ⟨a,h,g⟩
      rw [ZeroAction,if_pos (Stack.even_answer d h)] at g
      obtain ⟨_,u,rfl⟩ := g
      exact ⟨_,_,h,u,rfl⟩
  · rw [show 4*(2*j)=2*(4*j) by omega,base_iff d.four]
    constructor
    · intro h
      exact ⟨_,.base d,by rw [ZeroAction,if_neg (by omega : (4*j+1)%2≠0)]; omega⟩
    · rintro ⟨a,h,g⟩
      have := (base_iff d).mp h
      rw [ZeroAction,if_neg (by omega : a%2≠0)] at g
      omega

theorem out_zero :
    Eval (4*n+3) b ↔ ∃ a, Eval n a ∧ ZeroAction a b := by
  rw [show 4*n+3=2*(2*n+1)+1 by omega]
  constructor
  · rintro ⟨p,s,h,g⟩
    obtain ⟨_,_,t,rfl,rfl⟩ := unodd h
    obtain ⟨_,r,u,rfl,rfl⟩ := unodd t
    rw [show 2*(2*r)=4*r by omega,zero_move u.gen.pos] at g
    obtain ⟨_,f,z⟩ := g
    exact ⟨_,⟨_,_,u,f⟩,z⟩
  · rintro ⟨a,⟨_,s,h,g⟩,v⟩
    exact ⟨_,_,.odd (.odd h),by rw [show 2*(2*s)=4*s by omega,zero_move h.gen.pos]; exact ⟨_,g,v⟩⟩

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Seed
