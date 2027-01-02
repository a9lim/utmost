import Decidability.M4N2.Gliders.T19M7.Programs.TriTimerTail

/-!
# A single insertion between two M7 words proves permanent repetition

No knowledge of the insertion position or of the trit arguments is
needed in advance.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Timer

open Double Double.Seven Lap
variable {m n j k a b d r s p q z : Nat}
local notation "F" => Double.Seven.B

variable {w v u : Word}
local notation "M" => Double.Seven.start

variable {x y t b₀ l : Word} {i d₀ : Nat}

theorem insertion_value (a : March (j+1) (u++v) ((u++t)++v)) :
    nth (j+1) (M u)=M (u++t) := by
  have b := a.len
  simp only [List.length_append] at b
  have e : span (u++t)=2^(j+1)*span u := by
    rw [span,span,List.length_append,←Nat.pow_add]; congr 1; omega
  have r : clip u.length (M (u++v))=M u := residue _ _
  have g := truncate_nth u.length (M (u++v)) (j+1)
  rw [r,a.num,start_append (u++t),start_append u v,e,Nat.mul_assoc,Nat.add_sub_cancel_left] at g
  omega

theorem insertion_pos (a : March (j+1) (u++v) ((u++t)++v)) :
    0<M u := by
  have e : 2^(j+1)*M (u++v)>M ((u++t)++v) := by
    rw [←a.num,nth,Nat.pow_succ,Nat.mul_assoc]
    exact Nat.lt_of_le_of_lt (nth_range j _) (Nat.mul_lt_mul_of_pos_left
      (Double.Seven.bound a.pos) (Nat.two_pow_pos _))
  have b := a.len
  simp only [List.length_append] at b
  have f : span (u++t)=2^(j+1)*span u := by
    rw [span,span,List.length_append,←Nat.pow_add]; congr 1; omega
  by_cases z : M u=0
  · rw [start_append (u++t),start_append u v,f,Nat.mul_assoc,z,Nat.zero_add] at e; omega
  omega

theorem insertion (a : March (j+1) (u++v) ((u++t)++v)) : Writes u t := by
  have b := a.len
  simp only [List.length_append] at b
  have e := insertion_value a
  have z : 0<nth (j+1) (clip u.length (M (u++v))) := by
    rw [show clip u.length (M (u++v))=M u from residue _ _,e,start_append]
    have := insertion_pos a; omega
  have f := truncate_even a.safe z
  rw [show clip u.length (M (u++v))=M u from residue _ _] at f
  obtain ⟨p,h⟩ := Lap.realize (k:=j+1) (w:=u)
    (by rw [e,start_append]; have := insertion_pos a; omega)
    (fun i r => by
      by_cases d : i<j+1
      · exact f i d
      rw [show i=j+1 by omega,e,Double.Seven.start]; omega)
  have g : p=u++t := by
    apply Travel.mask_equal
    · rw [h.len,List.length_append]; omega
    · rw [h.num,Double.Seven.start,Double.Seven.start] at e; omega
  rw [Writes,show t.length=j+1 by omega,←g]; exact h

theorem link (a : March m w u) (b : March n u v) : March (m+n) w v := by
  induction a with
  | done => rwa [Nat.zero_add]
  | more t _ ih =>
    rw [Nat.succ_add]
    exact .more t (ih b)

theorem cut (a : March m w u) (b : March (m+n) w v) : March n u v := by
  induction a with
  | done => rwa [Nat.zero_add] at b
  | more t _ ih =>
    rw [Nat.succ_add] at b
    obtain ⟨_,h,q⟩ := b.move
    rw [t] at h; cases h
    exact ih q

def Insert (x y : Word) : Prop :=
  ∃ u v t : Word, t≠[] ∧ x=u++v ∧ y=(u++t)++v

def Light (w x : Word) : Prop :=
  ∃ k, check k w=false ∧ reply k w=some (I::I::I::x)

theorem Light.march (p : Light w x) : ∃ k, March (2*k+3) w x := by
  obtain ⟨_,g,h⟩ := p
  obtain ⟨_,m,e,_⟩ := progress g h
  cases e
  exact ⟨_,m⟩

theorem Light.trace (p : LiveAt (M w)) (h : March (2*k+3) w x) : Light w x := by
  have t : check k w=false := by
    cases t : check k w with
    | false => rfl
    | true =>
      have f := (signal_iff _ _).mpr ((check_ok _ _).mp t)
      rw [signal,test_eq,test_eq] at f
      exact False.elim ((clear_iff _ _).mpr (fun i _ => (p (i+1)).2) f)
  obtain ⟨v,a,b⟩ := open_word p k
  cases (cut (n:=0) h a).zero
  exact ⟨k,t,b⟩

theorem shorter (p : March m w x) (q : March n w y) (a : Insert x y) :
    ∃ u v t, t≠[] ∧ x=u++v ∧ y=(u++t)++v ∧ Writes u t := by
  obtain ⟨u,v,t,b,rfl,rfl⟩ := a
  have d := p.len
  have e := q.len
  simp only [List.length_append] at d e
  have r := List.length_pos_iff.mpr b
  have h : n=m+(t.length-1+1) := by omega
  rw [h] at q
  exact ⟨_,_,_,b,rfl,rfl,insertion (cut p q)⟩

theorem certificate (p : March m w x) (q : March n w y) (a : Insert x y) :
    ∃ d, Safe d (M w) := by
  obtain ⟨u,v,t,b,rfl,_,g⟩ := shorter p q a
  have f : Safe (u.length+t.length) (nth m (M w)) := by
    rw [p.num]
    apply Safe.extend (m:=u.length)
    rw [show clip u.length (M (u++v))=M u from residue _ _]
    exact g.safe_width b
  have l := restore p.safe f.live
  exact ⟨max (M w+m) (u.length+t.length),f.before l (k:=M w)
    Nat.lt_two_pow_self (by omega) (by omega)⟩

theorem shift_return (e : atBit m (j+1) (atBit m i n)=atBit m i n)
    (l : i≤k) : atBit m (k+(j+1)) n=atBit m k n := by
  rw [show k+(j+1)=i+(j+1)+(k-i) by omega,atBit_sum,atBit_sum m i (j+1),e,
    ←atBit_sum,show i+(k-i)=k by omega]

theorem prefix_return (h : Safe m (M w)) (a : March k w x)
    (e : atBit m (k+(j+1)) (M w)=atBit m k (M w)) (l : m≤x.length) :
    ∃ u v t, x=u++v ∧ u.length=m ∧ t.length=j+1 ∧ Writes u t := by
  let u := x.take m
  have b : u.length=m := by rw [List.length_take,Nat.min_eq_left l]
  have z : atBit m k (M w)=M u := by rw [h.project,a.num,start_take]
  have g : Safe m (M u) := z ▸ h.tail k
  rw [atBit_sum,z,g.project] at e
  have r : span u=2^(m+1) := by rw [span,b]
  obtain ⟨t,t₀,t₁⟩ := (low_iff (m:=j+1) (w:=u) g.positive).mpr
    ⟨fun i _ => (g.live i).2,by rw [r]; exact e⟩
  exact ⟨u,x.drop m,t,(List.take_append_drop _ _).symm,b,t₀,t₁⟩

theorem repeated (h : Safe m (M w)) :
    ∃ b d, 0<d ∧ ∀ k, b≤k → ∃ u v t, u.length=m ∧ t.length=2*d ∧
      March (2*k+3) w (u++v) ∧ Writes u t := by
  obtain ⟨i,j,_,g⟩ := h.period
  refine ⟨i+m,j+1,by omega,?_⟩
  intro k l
  obtain ⟨x,a,_⟩ := open_word h.live k
  have e : atBit m (2*k+3+(2*j+1+1)) (M w)=atBit m (2*k+3) (M w) := by
    rw [show 2*k+3+(2*j+1+1)=2*k+3+(j+1)+(j+1) by omega,
      shift_return g (by omega),shift_return g (by omega)]
  obtain ⟨u,v,t,rfl,s,f,d⟩ := prefix_return h a e (by rw [a.len]; omega)
  exact ⟨u,v,t,s,by omega,a,d⟩

theorem insert_iff (w : Word) :
    (∃ d, Safe d (M w)) ↔ ∃ x y, Light w x ∧ Light w y ∧ Insert x y := by
  constructor
  · rintro ⟨m,h⟩
    obtain ⟨b,d,r,p⟩ := repeated h
    obtain ⟨u,v,t,_,l,a,g⟩ := p b (by omega)
    have f := link a ((show March t.length u (u++t) from g).append v)
    rw [show 2*b+3+t.length=2*(b+d)+3 by omega] at f
    exact ⟨_,_,Light.trace h.live a, Light.trace h.live f,
      u,v,t,List.length_pos_iff.mp (by omega),rfl,rfl⟩
  · rintro ⟨x,y,h,g,e⟩
    obtain ⟨_,p⟩ := h.march
    obtain ⟨_,q⟩ := g.march
    exact certificate p q e

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Timer
