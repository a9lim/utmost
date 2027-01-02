import Decidability.M4N2.Gliders.T19M7.Gaps.TriGapPump

/-!
# The first high bit that makes M7 return

If B(r)=0, every single-bit extension r+2^k with r<2^k
has a positive return exactly at one parity beyond a threshold,
provided a finite signed continuation exists.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Seed

open Double Double.Seven Lap
variable {m n j k a b d r s p q z : Nat}
local notation "F" => Double.Seven.B

inductive Generated : Nat → Prop where
 | one : Generated 1
 | twice {s : Nat} : Generated s → Generated (2*s)
 | use {s n : Nat} : Generated s → Gives s n → Generated (2*n)

inductive OpenTop : Nat → Nat → Nat → Prop where
 | zero : OpenTop 0 1 1
 | odd {n p s : Nat} : OpenTop n p s → OpenTop (2*n+1) (1-p) (2*s)
 | passed {n p s : Nat} : E n → 0<F n → OpenTop (F n) p s → OpenTop (4*n) (1-p) (2*s)
 | direct {n p s t : Nat} : E n → OpenTop n p s → Gives s t → OpenTop (4*n) p (2*t)

theorem Generated.pos (h : Generated n) : 0<n := by
  induction h with
  | one | twice => omega
  | use _ g => have := Double.grows g; omega

theorem OpenTop.gen (h : OpenTop n p s) : Generated s := by
  induction h with
  | zero => exact .one
  | odd _ ih | passed _ _ _ ih => exact .twice ih
  | direct _ _ g ih => exact .use ih g

theorem OpenTop.miss (h : OpenTop n p s) : F n=0 := by
  induction h with
  | zero => exact Double.Seven.zero
  | odd _ ih => rw [Double.Seven.odd,ih]
  | passed e _ _ ih => rw [Double.Seven.nested e,ih]
  | direct e _ _ ih => rw [Double.Seven.nested e,ih,Double.Seven.zero]

theorem OpenTop.bit (h : OpenTop n p s) : p≤1 := by
  induction h <;> omega

theorem highE (l : n<2^k) (e : E n) : E (n+2^k) := by
  have t := reflected (n:=n) (m:=2^k-n) (k:=k) (by omega) (by omega) e
  exact reflected (k:=k+1) (by rw [Nat.pow_succ]; omega) (by omega) t

theorem pure (j) : E (2^(2*j)) ∧ F (2^(2*j))=0 := by
  induction j with
  | zero => exact ⟨.odd 0,by rw [Nat.pow_zero,show 1=2*0+1 by decide,Double.Seven.odd,Double.Seven.zero]⟩
  | succ j ih =>
    rw [Nat.mul_succ,Nat.pow_add,show 2^2=4 by decide,Nat.mul_comm (2^(2*j))]
    exact ⟨ih.1.four,by rw [Double.Seven.nested ih.1,ih.2,Double.Seven.zero]⟩

theorem power (k) :
    (0<F (2^k) ↔ k%2=1) ∧ (0<F (2^k) → F (2^k)+1=2^(k+1)) := by
  rcases natCases k with ⟨j,rfl⟩|⟨j,rfl⟩
  · rw [(pure j).2]
    constructor
    · constructor <;> omega
    · intro; contradiction
  · rw [Nat.pow_succ 2 (2*j+1),Nat.pow_succ 2 (2*j),Nat.mul_comm (2^(2*j)) 2,
      Double.Seven.base (pure j).1]
    have := (pure j).1.pos
    exact ⟨⟨fun _ => by omega,fun _ => by omega⟩,fun _ => by omega⟩

theorem shiftOdd (n k) : F (2*n+1+2^(k+1))=2*F (n+2^k) := by
  rw [Nat.pow_succ,show 2*n+1+2^k*2=2*(n+2^k)+1 by omega,Double.Seven.odd]

theorem shiftFour (e : E n) (l : n<2^k) :
    F (4*n+2^(k+2))=2*F (F (n+2^k)) := by
  rw [Nat.pow_add,show 4*n+2^k*2^2=4*(n+2^k) by omega,Double.Seven.nested (highE l e)]

theorem shiftPositive (l : n<2^k) (p : 0<F n) :
    F (n+2^k)=F n+2^(k+1) := by
  have := Lap.top l
  rw [Nat.pow_succ]; omega

theorem bridge (l : n<2^k) (a : F n=0) (h : 0<F (n+2^k)) :
    ∃ s, OpenTop n (k%2) s ∧ F (n+2^k)+s=2^(k+1) := by
  induction n using Nat.strongRecOn generalizing k with
  | _ n ih =>
    by_cases b : n=0
    · subst n
      rw [Nat.zero_add] at h ⊢
      rw [(power k).1.mp h]
      exact ⟨_,.zero,(power k).2 h⟩
    rcases E.full (Nat.pos_of_ne_zero b) with e|⟨j,rfl,e⟩
    · rcases e.split with ⟨i,rfl⟩|⟨i,rfl,d⟩
      · cases k with
        | zero => exfalso; omega
        | succ k =>
          rw [Double.Seven.odd] at a
          rw [Nat.pow_succ] at l
          rw [shiftOdd] at h ⊢
          obtain ⟨s,t,z⟩ := ih i (by omega) (k:=k) (by omega) (by omega) (by omega)
          rw [show (k+1)%2=1-k%2 by omega,Nat.pow_succ 2 (k+1)]
          exact ⟨_,.odd t,by omega⟩
      · have := d.pos
        match k with
        | 0 | 1 => exfalso; omega
        | k+2 =>
          rw [Nat.pow_add] at l
          have u : i<2^k := by omega
          rw [Double.Seven.nested d] at a
          rw [shiftFour d u] at h ⊢
          by_cases g : 0<F i
          · have f := Double.Seven.bound d.pos
            rw [shiftPositive u g] at h ⊢
            obtain ⟨s,t,z⟩ := ih (F i) (by omega) (k:=k+1) (by rw [Nat.pow_succ]; omega)
              (by omega) (by omega)
            rw [show (k+2)%2=1-(k+1)%2 by omega,Nat.pow_succ 2 (k+2)]
            change F (F i+2^(k+1))+s=2^(k+2) at z
            exact ⟨_,.passed d g t,by omega⟩
          · have c := Lap.positive_input (n:=F (i+2^k)) (by omega)
            obtain ⟨s,t,z⟩ := ih i (by omega) u (by omega) c
            have y := (mirror (by rwa [Nat.add_comm] : s+F (i+2^k)=2^(k+1))
              t.gen.pos).2 (by omega)
            rw [show (k+2)%2=k%2 by omega,Nat.pow_succ 2 (k+2),
              Nat.pow_succ 2 (k+1)]
            have := Double.Seven.bound c
            rw [Nat.pow_succ] at z
            exact ⟨_,.direct d t y,by rw [Nat.pow_succ]; omega⟩
    · rw [Double.Seven.base e] at a
      have := e.pos
      exfalso; omega

theorem OpenTop.positive (h : OpenTop n p s) (l : n<2^k)
    (e : k%2=p) (u : s<2^(k+1)) :
    0<F (n+2^k) ∧ F (n+2^k)+s=2^(k+1) := by
  induction h generalizing k with
  | zero =>
    rw [Nat.zero_add]
    have := (power k).1.mpr e
    exact ⟨this,(power k).2 this⟩
  | @odd n p s g ih =>
    cases k with
    | zero => exfalso; omega
    | succ k =>
      rw [shiftOdd,Nat.pow_succ 2 (k+1)]
      rw [Nat.pow_succ] at l u
      have := g.bit
      obtain ⟨b,t⟩ := ih (k:=k) (by omega) (by omega) (by omega)
      constructor <;> omega
  | @passed n p s d g h ih =>
    have := d.pos
    match k with
    | 0 | 1 => exfalso; omega
    | j+2 =>
      rw [Nat.pow_add] at l
      rw [Nat.pow_succ 2 (j+2)] at u
      have v : n<2^j := by omega
      have a := Double.Seven.bound d.pos
      have t := h.bit
      obtain ⟨b,x⟩ := ih (k:=j+1) (by rw [Nat.pow_succ]; omega) (by omega)
        (show s<2^(j+2) by omega)
      rw [shiftFour d v,shiftPositive v g,Nat.pow_succ 2 (j+2)]
      change F (F n+2^(j+1))+s=2^(j+2) at x
      constructor <;> omega
  | @direct n p s t d h g ih =>
    have := d.pos
    match k with
    | 0 | 1 => exfalso; omega
    | j+2 =>
      rw [Nat.pow_add] at l
      rw [Nat.pow_succ 2 (j+2),Nat.pow_succ 2 (j+1)] at u
      have v : n<2^j := by omega
      have := Double.grows g
      obtain ⟨a,b⟩ := ih v (by omega) (by omega)
      have f := (mirror (by rwa [Nat.add_comm] : s+F (n+2^j)=2^(j+1)) h.gen.pos).1 t g (by omega)
      rw [shiftFour d v,Nat.pow_succ 2 (j+2),Nat.pow_succ 2 (j+1)]
      constructor <;> omega

theorem OpenTop.unique (h : OpenTop n p s) (g : OpenTop n q r) : p=q ∧ s=r := by
  induction h generalizing q r with
  | zero =>
    generalize he : 0=n at g
    cases g with
    | zero => exact ⟨rfl,rfl⟩
    | odd => exfalso; omega
    | passed d | direct d => have := d.pos; exfalso; omega
  | @odd n p s h ih =>
    generalize he : 2*n+1=j at g
    cases g with
    | @odd m _ _ f =>
      cases (show n=m by omega)
      obtain ⟨rfl,rfl⟩ := ih f
      exact ⟨rfl,rfl⟩
    | _ => exfalso; omega
  | @passed n p s d v h ih =>
    generalize he : 4*n=j at g
    cases g with
    | @passed m _ _ _ _ f =>
      cases (show n=m by omega)
      obtain ⟨rfl,rfl⟩ := ih f
      exact ⟨rfl,rfl⟩
    | @direct m _ _ _ _ f =>
      cases (show n=m by omega)
      rw [f.miss] at v; contradiction
    | _ => have := d.pos; exfalso; omega
  | @direct n p s t d h b ih =>
    generalize he : 4*n=j at g
    cases g with
    | @passed m _ _ _ v =>
      cases (show n=m by omega)
      rw [h.miss] at v; contradiction
    | @direct m _ _ _ _ f w =>
      cases (show n=m by omega)
      obtain ⟨rfl,rfl⟩ := ih f
      cases uniqueA b w
      exact ⟨rfl,rfl⟩
    | _ => have := d.pos; exfalso; omega

theorem OpenTop.iff (h : OpenTop n p s) (l : n<2^k) :
    0<F (n+2^k) ↔ k%2=p ∧ s<2^(k+1) := by
  constructor
  · intro g
    obtain ⟨t,a,b⟩ := bridge l h.miss g
    obtain ⟨rfl,rfl⟩ := a.unique h
    exact ⟨rfl,by omega⟩
  · exact fun g => (h.positive l g.1 g.2).1

theorem OpenTop.eligible (h : OpenTop n p s) : s=1 ∨ E n := by
  cases h with
  | zero => exact .inl rfl
  | odd => exact .inr (.odd _)
  | passed e | direct e => exact .inr e.four

theorem gen_iff (s) : Generated s ↔ ∃ r p, OpenTop r p s := by
  constructor
  · intro g
    induction g with
    | one => exact ⟨_,_,.zero⟩
    | twice _ ih =>
      obtain ⟨_,_,h⟩ := ih
      exact ⟨_,_,.odd h⟩
    | use _ u ih =>
      obtain ⟨_,_,h⟩ := ih
      rcases h.eligible with rfl|e
      · cases one_only u
      exact ⟨_,_,.direct e h u⟩
  · rintro ⟨_,_,h⟩
    exact h.gen

theorem gen_exact (s) : Generated s ↔
    ∃ r k, r<2^k ∧ F r=0 ∧ 0<F (r+2^k) ∧ F (r+2^k)+s=2^(k+1) := by
  constructor
  · intro g
    obtain ⟨n,p,h⟩ := (gen_iff _).mp g
    let j := 2*(s+n)+p
    have l : n<2^j := Nat.lt_of_lt_of_le Nat.lt_two_pow_self
      (Nat.pow_le_pow_right (by decide : 0<2) (by unfold j; omega))
    have f : s<2^(j+1) := Nat.lt_of_lt_of_le Nat.lt_two_pow_self
      (Nat.pow_le_pow_right (by decide : 0<2) (by unfold j; omega))
    exact ⟨_,_,l,h.miss,h.positive l (by have := h.bit; unfold j; omega) f⟩
  · rintro ⟨_,_,l,a,g,u⟩
    obtain ⟨t,b,d⟩ := bridge l a g
    exact (show t=s by omega) ▸ b.gen

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Seed
