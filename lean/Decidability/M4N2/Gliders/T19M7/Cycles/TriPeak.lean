import Decidability.M4N2.Gliders.T19M7.Cycles.TriMax

/-!
# Looking for peaks of T19 cycles

For a fixed width it is enough to enumerate shortest returning
prefixes and extend them only by zeros.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Reverse

open Utmost W Result Joint Suffix Budget Engine Engine.State Tiles.Golden.TriPos

variable {b c a x y z r : W} {v u : Tri.Result} {m n j k : Nat}
  {p q w l s : Word} {f g h : Engine.Pair} {t₁ t₂ : Engine.State}
  {a₁ a₂ d : Nat}

open Travel Double.Seven

theorem full (p : Nonzero x) (k) : width (asc e k x)=width x+k := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [Nat.add_comm k,asc_add]
    change width (asc e k (shift x))=_
    rw [ih (shift_nonzero p)]
    have t := shift_bound x
    by_cases h : width (shift x) < width x+1
    · obtain ⟨j,r⟩ := extra h
      exact (p _ r).elim
    · omega

theorem over (p : x≠e) (k) : width x+k ≤ width (asc e (k+1) x) := by
  have t : Nonzero (shift x) := by
    intro n; cases x with
    | e => contradiction
    | i | t | o => cases n <;> intro <;> contradiction
  rw [Nat.add_comm k,asc_add]
  change width x+k ≤ width (asc e k (shift x))
  rw [full t]
  have g : width x ≤ width (shift x) := by
    by_cases a : width (shift x)<width x
    · obtain ⟨n,rfl⟩ := extra (Nat.lt_succ_of_lt a)
      rw [shift,width_zero,width_empty,width] at a
      omega
    · omega
  omega

theorem asc_fixed (h : asc e (k+1) x=x) : x=e := by
  cases k with
  | zero => cases x <;> first | rfl | cases h
  | succ k =>
    by_cases p : x=e
    · exact p
    have := over p (k+1)
    rw [h] at this; exfalso; omega

theorem marker (p : Route Takes k (t x) y) : y=t (asc e k x) := by
  induction k generalizing x y with
  | zero => exact p.zero.symm
  | succ k ih =>
    obtain ⟨z,a,b⟩ := p.first
    cases Result.nextW.inj (a.unique (.marker _))
    rw [Nat.add_comm k,asc_add]
    exact ih b

theorem trapped (p : Route Takes (k+1) (t x) (t x)) : x=e :=
  asc_fixed (W.t.inj (marker p)).symm

def Prefix (x : W) := ∀ y z, x=cat y z → z≠e → H y hit

theorem trySplit (x : W) (R : W → Prop) (test : ∀ a, R a ∨ ¬R a) :
    (∃ a z, x=cat a z ∧ z≠e ∧ R a) ∨ ∀ a z, x=cat a z → z≠e → ¬R a := by
  induction x generalizing R with
  | e =>
    right
    intro a z d n
    cases a <;> first | contradiction | cases d; contradiction
  | o x ih =>
    rcases test e with t|t
    · exact .inl ⟨e,_,rfl,by simp,t⟩
    rcases ih (fun a => R (o a)) (fun a => test _) with ⟨a,z,rfl,n,w⟩|r
    · exact .inl ⟨o a,z,rfl,n,w⟩
    · right
      intro a z d n
      cases a with
      | e => exact t
      | o a => exact r a z (W.o.inj d) n
      | _ => contradiction
  | i x ih =>
    rcases test e with t|t
    · exact .inl ⟨e,_,rfl,by simp,t⟩
    rcases ih (fun a => R (i a)) (fun a => test _) with ⟨a,z,rfl,n,w⟩|r
    · exact .inl ⟨i a,z,rfl,n,w⟩
    · right
      intro a z d n
      cases a with
      | e => exact t
      | i a => exact r a z (W.i.inj d) n
      | _ => contradiction
  | t x ih =>
    rcases test e with t|t
    · exact .inl ⟨e,_,rfl,by simp,t⟩
    rcases ih (fun a => R (W.t a)) (fun a => test _) with ⟨a,z,rfl,n,w⟩|r
    · exact .inl ⟨W.t a,z,rfl,n,w⟩
    · right
      intro a z d n
      cases a with
      | e => exact t
      | t a => exact r a z (W.t.inj d) n
      | _ => contradiction

theorem shortest (p : Takes x y) :
    ∃ a b z k, x=cat a z ∧ Prefix a ∧ Takes a b ∧
         width a+1=width b+k ∧ y=cat b (asc e k z) := by
  -- Pick a shortest returning prefix. The decision on a single
  -- prefix is total even if the outer orbit diverges.
  have q : ∀ l x, width x=l → ∀ y, Takes x y →
      ∃ a b z, x=cat a z ∧ Prefix a ∧ Takes a b := by
    intro l
    induction l using Nat.strongRecOn with
    | _ l ih =>
      intro x he y g
      have test : ∀ a, (∃ b, Takes a b) ∨ ¬∃ b, Takes a b := by
        intro a
        obtain ⟨r,h⟩ := solve a
        cases r with
        | nextW => exact .inl ⟨_,h⟩
        | exit | hit => right; rintro ⟨_,f⟩; cases h.unique f
      rcases trySplit x _ test with d|d
      · obtain ⟨a,z,rfl,n,b,t⟩ := d
        have h : 0<width z := by cases z <;> simp_all only [ne_eq,not_true_eq_false,width,reduceCtorEq] <;> omega
        rw [width_cat] at he
        obtain ⟨a',b',z',rfl,u,v⟩ := ih (width a) (by omega) a rfl b t
        exact ⟨_,_,_,assoc _ _ _,u,v⟩
      refine ⟨x,y,e,(cat_e _).symm,?_,g⟩
      rintro a z rfl nz
      obtain ⟨v,u⟩ := solve a
      cases v with
      | hit => exact u
      | nextW b => exact (d a z rfl nz ⟨b,u⟩).elim
      | exit b =>
        obtain ⟨_,_,f⟩ := extend u (by simp)
        cases (f e z).unique g
  obtain ⟨a,b,z,rfl,u,v⟩ := q _ _ rfl _ p
  obtain ⟨k,d,f⟩ := extend v (by simp)
  exact ⟨_,_,_,_,rfl,u,v,d,Result.nextW.inj (p.unique (f e z))⟩

theorem peak (p : Takes x y) (l : width y ≤ width x) :
    ∃ a b n k, x=cat a (Block.zeros n e) ∧ Prefix a ∧ Takes a b ∧
         width a+1=width b+k ∧ 0<k ∧ y=cat b (asc e k (Block.zeros n e)) ∧
         (n=0 ∨ width y=width x) := by
  obtain ⟨a,b,z,k,rfl,u,v,d,rfl⟩ := shortest p
  rw [width_cat,width_cat] at l
  have g : 0<k := by
    cases k with
    | zero => rw [asc] at l; omega
    | succ k => omega
  rcases Short.pick z with ⟨n,rfl⟩|r
  · refine ⟨a,b,n,k,rfl,u,v,d,g,rfl,?_⟩
    rw [width_cat,width_cat]
    cases n with
    | zero => exact .inl rfl
    | succ n =>
      cases k with
      | zero => contradiction
      | succ k =>
        have := over (x:=Block.zeros (n+1) e) (by simp [Block.zeros]) k
        exact .inr (by omega)
  · rw [full r] at l; exfalso; omega

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Reverse
