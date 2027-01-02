import Decidability.M4N2.Gliders.T19M7.Cycles.TriLow

/-!
# The boundary that consumes a unit of width

On T19 start at D(0) on a binary word w. We want to read off the
arithmetic result of one A call as the position of a trit carry.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Reverse

open Utmost W Result Joint Suffix Budget Engine Engine.State Tiles.Golden.TriPos

variable {b c a x y z r : W} {v u : Tri.Result} {m n j k : Nat}
  {p q w l s : Word} {f g h : Engine.Pair} {t₁ t₂ : Engine.State}
  {a₁ a₂ d : Nat}

open Travel Double.Seven

def Prints (w p : Word) : Prop :=
  ∃ r v q, w=put O r (I :: v) ∧ Space.probe v 0 = some q ∧ p=put I r q

theorem digits_zero (r v) : Double.Seven.B (mask (put O r v)) = 2^r * Double.Seven.B (mask v) := by
  induction r with
  | zero => rw [Nat.pow_zero,Nat.one_mul]; rfl
  | succ r ih =>
    rw [put,mo,Double.Seven.start,Double.Seven.odd,ih,Nat.pow_succ,Nat.mul_comm (2^r) 2,
      Nat.mul_assoc]

theorem digits_one (r v) : mask (put I r v) = 2^r * mask v := by
  induction r with
  | zero => rw [Nat.pow_zero,Nat.one_mul]; rfl
  | succ r ih =>
    rw [put,mi,Double.Seven.start,ih,Nat.pow_succ,Nat.mul_comm (2^r) 2,
      Nat.mul_assoc]

theorem Prints.masked (p : Prints w l) :
    Double.Seven.B (mask w) = mask l ∧ 0 < mask l := by
  obtain ⟨r,v,q,rfl,g,rfl⟩ := p
  have t := returned g
  rw [digits_zero,digits_one,mi,←t.1]
  exact ⟨rfl,Nat.mul_pos (Nat.two_pow_pos _) t.2⟩

theorem split (w : Word) :
    (∃ r, w=put O r []) ∨ (∃ r v, w=put O r (I :: v)) := by
  induction w with
  | nil => exact .inl ⟨0,rfl⟩
  | cons j w ih =>
    rcases bit j with rfl|rfl
    · rcases ih with ⟨r,rfl⟩|⟨r,v,rfl⟩
      · exact .inl ⟨r+1,rfl⟩
      · exact .inr ⟨r+1,v,rfl⟩
    · exact .inr ⟨0,_,rfl⟩

theorem of_masked (len : l.length=w.length+1) (p : Double.Seven.B (mask w) = mask l)
    (h : 0 < mask l) : Prints w l := by
  rcases split w with ⟨r,rfl⟩|⟨r,v,rfl⟩
  · rw [digits_zero,show mask []=0 by rfl,Double.Seven.zero,Nat.mul_zero] at p
    exfalso; omega
  rw [digits_zero,mi] at p
  cases t : Space.probe v 0 with
  | none => rw [(no_return v).mpr t,Nat.mul_zero] at p; exfalso; omega
  | some q =>
    refine ⟨r,v,q,rfl,t,mask_equal ?_ ?_⟩
    · rw [Space.probe,put,List.append_nil] at t
      have := Space.prefix_cost _ t
      simp only [length_put,List.length_cons] at len ⊢
      omega
    · rw [digits_one,←(returned t).1,p]

theorem arithmetic (len : l.length=w.length+1) (h : 0 < mask l) :
    Double.Gives (Double.c w) (Double.c l) ↔ Prints w l := by
  have t := mirror (sum w) (Double.pos w)
  have f := sum l
  rw [len,Nat.pow_succ] at f
  constructor
  · intro a
    have := t.1 _ a (by omega)
    exact of_masked len (by omega) h
  · intro a
    have b := a.masked.1
    have d := t.2 (by omega)
    rwa [show 2*2^w.length - Double.Seven.B (mask w)=Double.c l by omega] at d

abbrev D0 (w : Word) : Engine.Pair := (go (nextW (o e)),w)
abbrev Up (n : Nat) : W := asc e n (o e)
abbrev Down (n : Nat) : W := t (jump e (Block.zeros n e))
abbrev After (n : Nat) (w : Word) : Engine.Pair := (go (nextW (Down n)),w)
abbrev Body (n : Nat) (w : Word) : Word := put I (2*n) (O :: O :: w)
abbrev Form (n : Nat) (w : Word) : Word := put I (2*n+2) (O :: O :: w)

theorem odd_up (n : Nat) : Up (2*n+1) = i (Block.zeros n e) := by
  rw [Up,Nat.add_comm,asc_add,show asc e 1 (o e)=i e by rfl,Block.even_on_i]

theorem even_up (n : Nat) : Up (2*n+2) = t (Block.zeros n e) := by
  change jump e (Up (2*n+1)) = _
  rw [odd_up]; rfl

theorem lower_up (r : Nat) : r+1 ≤ width (Up r) := by
  cases r with
  | zero => decide
  | succ k =>
    rcases natCases k with ⟨n,rfl⟩|⟨n,rfl⟩
    · rw [odd_up,width,width_zero,width]; omega
    · rw [even_up,width,width_zero,width]; omega

theorem width_empty (n : Nat) : width (jump e (Block.zeros n e)) = 2*n := by
  rw [Block.early,width_one]; show 0 + 2*n = 2*n; omega

theorem decrease (p : Trace e f g) : total g ≤ total f := by
  obtain ⟨k,d,_⟩ := p.lift
  omega

theorem sep (q : Spill f) (p : Trace e f g) (h : total f ≤ total g) : f=g := by
  cases p with
  | same => rfl
  | more d t =>
    have := decrease t
    cases d <;> try contradiction
    obtain ⟨j,rfl⟩ := q
    simp only [total,mass,score,width,width_empty,width_zero] at *
    exfalso; omega

theorem pass (p : Trace e f g) (d : Hop e f h) (g' : f≠g) : Trace e h g := by
  cases p with
  | same => contradiction
  | more a r => cases d.det a; exact r

theorem readZeros (x : W) (r : Nat) (w : Word) :
    Trace e (go (nextW x),put O r w) (go (nextW (asc e r x)),w) := by
  induction r generalizing x with
  | zero => exact .same _
  | succ r ih =>
    rw [put,Nat.add_comm r,asc_add]
    exact .more (.tickD _ _) (ih _)

theorem readP (p : Space.probe w 0 = some (put I k (O :: O :: s))) (r : Nat) :
    Trace e (D0 (put O r (I :: w))) (callT (Up (r+k)),s) := by
  obtain ⟨j,l,h⟩ := (Trace.fromObservation (Boundary.see p)).lift
  change 1 + w.length = 1 + s.length + j at l
  rw [Space.probe,put,List.append_nil] at p
  have t := Space.prefix_cost _ p
  simp only [length_put,List.length_cons] at t
  rw [Up,asc_add,show k=j by omega]
  exact (readZeros _ _ _).join (.more (.turnD _ _) (h e (Up r)))

theorem form_mask (n s) : 0 < mask (Form n s) := by
  rw [Form,digits_one,mo]
  exact Nat.mul_pos (Nat.two_pow_pos _) (Nat.succ_pos _)

theorem form_eq (p : put I k (O :: O :: w)=put I j (O :: O :: s)) :
    k=j ∧ w=s := by
  have a := congrArg (Control.runLength I) p
  rw [Space.read_all (by decide : I≠O),Space.read_all (by decide : I≠O)] at a
  obtain ⟨rfl,z⟩ := Prod.mk.inj (Option.some.inj a)
  exact ⟨rfl,(List.cons.inj z).2⟩

theorem toSite (h : Prints w (Form n s)) :
    Trace e (D0 w) (Lap.Site n s) := by
  obtain ⟨r,v,q,rfl,p,l⟩ := h
  obtain ⟨k,t,rfl⟩ := (Cross.action p).1
  rw [← put_add] at l
  obtain ⟨a,rfl⟩ := form_eq l
  have g := readP p r
  rwa [←a,even_up] at g

theorem no_more (p : Trace e f (Lap.Site n s)) (d : Trace e f g)
    (h : total (Lap.Site n s) ≤ total g) : Trace e g (Lap.Site n s) := by
  rcases d.aligned p with a|a
  · exact a
  · rw [←sep (Lap.spill _ _) a h]; exact .same _

theorem sterile (a : Trace e (callT (Block.zeros j e),w) (Lap.Site n s)) : False := by
  induction j generalizing w with
  | zero =>
    have t : Trace e (callT e,w) (Lap.Site n s) := a
    cases t with | more p => cases p
  | succ j ih =>
    exact ih (w:=O::O::w) (pass a (.zero _ _) (by simp [Lap.Site,Block.zeros]))

theorem failure (d : Space.probe w 0 = none) (r : Nat) :
    ∃ v, Trace e (D0 (put O r (I :: w))) (go v,[]) ∧
      (put O r (I :: w)).length+1 ≤ score v := by
  obtain ⟨z,f⟩ := Suffix.run_total (exit e) w
  have t : z≠hit := by
    intro g; subst z
    obtain ⟨_,h⟩ := Cross.need (b:=e) (x:=e) f
    rw [d] at h; contradiction
  obtain ⟨k,a,g⟩ := run_extend f t
  change 1 + w.length = score z + k at a
  have h : add z (asc e k (Up r)) ≠ hit := by cases z <;> simp_all only [add,ne_eq,not_true_eq_false,not_false_eq_true,reduceCtorEq]
  have u := Trace.eval (g e (Up r)) h []
  rw [List.append_nil] at u
  refine ⟨_,(readZeros _ _ _).join (.more (.turnD _ _) u),?_⟩
  have k' := lower_up (r+k)
  rw [Up,asc_add] at k'
  cases z with
  | hit => contradiction
  | nextW | exit =>
    simp only [length_put,List.length_cons,add,score,width_cat,Up] at a ⊢
    omega

theorem ofSite (len : (Form n s).length=w.length+1)
    (h : Trace e (D0 w) (Lap.Site n s)) : Prints w (Form n s) := by
  have m : total (Lap.Site n s) = w.length+1 := by
    simp only [Form,total,mass,width,width_zero,length_put,List.length_cons] at len ⊢
    omega
  rcases split w with ⟨r,rfl⟩|⟨r,v,rfl⟩
  · have g := readZeros (o e) r []
    have l := no_more h g (by
      rw [m]; simp only [total,mass,score,length_put,List.length_nil]
      have := lower_up r
      unfold Up at this; omega)
    cases l.finished
  cases t : Space.probe v 0 with
  | none =>
    obtain ⟨z,a,b⟩ := failure t r
    have d := no_more h a (by rw [m]; exact b)
    cases d.finished
  | some q =>
    obtain ⟨k,y,rfl⟩ := (Cross.action t).1
    have g := readP t r
    have a : total (Lap.Site n s) ≤ total (callT (Up (r+k)),y) := by
      rw [Space.probe,put,List.append_nil] at t
      have := Space.prefix_cost _ t
      have := lower_up (r+k)
      rw [m]
      simp only [total,mass,length_put,List.length_cons] at *
      omega
    have d := no_more h g a
    generalize u : r+k=j at d a
    cases j with
    | zero => exact (sterile (j:=1) d).elim
    | succ j =>
      rcases natCases j with ⟨z,rfl⟩|⟨z,rfl⟩
      · rw [odd_up] at d
        exact (sterile (pass d (.one _ _) (by simp [Lap.Site]))).elim
      · rw [even_up] at d a
        have c : total (Lap.Site z y) ≤ total (Lap.Site n s) := by
          rw [m,Lap.measure]
          rw [Space.probe,put,List.append_nil] at t
          have := Space.prefix_cost _ t
          simp only [length_put,List.length_cons,wrap] at *; omega
        obtain ⟨rfl,rfl⟩ := Lap.site_eq (sep (Lap.spill _ _) d c)
        refine ⟨r,v,_,rfl,t,?_⟩
        rw [←put_add,u]

theorem site_iff (len : (Form n s).length=w.length+1) :
    Double.Gives (Double.c w) (Double.c (Form n s)) ↔ Trace e (D0 w) (Lap.Site n s) :=
  (arithmetic len (form_mask n s)).trans ⟨toSite,ofSite len⟩

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Reverse
