import Decidability.M4N2.Gliders.T19M7.Depth.TriDepthPlain

/-!
# Discarding the padding, and choosing a single last marker
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Depth

open W Result Joint Suffix Reverse
variable {x y z u v w a b c r s : W} {m n j k d l p q : Nat}
open Glyph
variable {f g h b₀ l₀ : Text}

def keep : Glyph → Bool
 | zero | one | two => true
 | _ => false

def erase (L : Text → Prop) (f : Text) := ∃ g, L g ∧ f=g.filter keep

variable {L J : Text → Prop}

theorem filtered (p : Star L g) : Star (erase L) (g.filter keep) := by
  induction p with
  | nil => exact .nil
  | cons h _ ih => rw [List.filter_append]; exact .cons ⟨_,h,rfl⟩ ih

theorem unfiltered (p : Star (erase L) f) : erase (Star L) f := by
  induction p with
  | nil => exact ⟨_,.nil,rfl⟩
  | cons h _ ih =>
    obtain ⟨_,p,rfl⟩ := h
    obtain ⟨_,q,rfl⟩ := ih
    exact ⟨_,.cons p q,(List.filter_append ..).symm⟩

theorem Reg.erase (p : Reg L) : Reg (Depth.erase L) := by
  induction p with
  | empty => exact Reg.empty.of_iff (fun _ => ⟨fun ⟨_,h,_⟩ => h,False.elim⟩)
  | atom w =>
    refine (Reg.atom (w.filter keep)).of_iff ?_
    intro x
    exact ⟨fun ⟨_,h,p⟩ => h ▸ p,fun h => ⟨_,rfl,h⟩⟩
  | alt _ _ a b =>
    refine (a.alt b).of_iff ?_
    intro x
    constructor
    · rintro ⟨_,h|h,rfl⟩
      · exact .inl ⟨_,h,rfl⟩
      exact .inr ⟨_,h,rfl⟩
    · rintro (⟨_,h,rfl⟩|⟨_,h,rfl⟩)
      · exact ⟨_,.inl h,rfl⟩
      exact ⟨_,.inr h,rfl⟩
  | cat _ _ a b =>
    refine (a.cat b).of_iff ?_
    intro x
    constructor
    · rintro ⟨_,⟨u,v,c,d,rfl⟩,rfl⟩
      exact ⟨_,_,⟨_,c,rfl⟩,⟨_,d,rfl⟩,List.filter_append ..⟩
    · rintro ⟨_,_,⟨_,c,rfl⟩,⟨_,d,rfl⟩,rfl⟩
      exact ⟨_,⟨_,_,c,d,rfl⟩,(List.filter_append ..).symm⟩
  | star _ a =>
    refine a.star.of_iff ?_
    intro x
    exact ⟨fun ⟨_,h,p⟩ => p.symm ▸ filtered h,unfiltered⟩

theorem erase_pack (x m) : (pack x m).filter keep=raw x := by
  have t : (raw x).filter keep=raw x := by
    induction x <;> simp [raw,keep, *]
  have z : (dots m).filter keep=[] := by
    induction m with
    | zero => rfl
    | succ m ih =>
      change (dot::dots m).filter keep=[]
      exact ih
  rw [pack,List.filter_append,t]
  change raw x++(dots m).filter keep=_
  rw [z,List.append_nil]

theorem erase_iff : Plain x f ↔ erase (Language x) f := by
  constructor
  · rintro ⟨n,y,g,rfl⟩
    have := size g
    exact ⟨_,⟨_,_,width x+n-width y,g,by omega,rfl⟩,(erase_pack _ _).symm⟩
  · rintro ⟨_,⟨n,y,d,h,_,rfl⟩,rfl⟩
    exact ⟨_,_,h,erase_pack _ _⟩

theorem plain_reg (p : Finishes x) : Reg (Plain x) :=
  ((reg_iff _).mpr p).erase.of_iff (fun _ => erase_iff)

theorem direct_yes (p : Accept x) : ∃ k, direct k x=some true := by
  induction p with
  | done g =>
    exact ⟨1,by rw [direct,(correct _).unique g]⟩
  | step g _ ih =>
    obtain ⟨k,t⟩ := ih
    exact ⟨k+1,by rw [direct,(correct _).unique g]; exact t⟩

theorem verified (p : Accept x) : Finishes x := by
  obtain ⟨_,q⟩ := direct_yes p
  exact ⟨_,true,by rw [test,q]⟩

theorem direct_no (p : direct k x=some false) (z) : direct k (cat x z)=some false := by
  induction k generalizing x z with
  | zero => contradiction
  | succ k ih =>
    rw [direct] at p ⊢
    have d := correct x
    cases t : play x with
    | hit => rw [t] at p; cases p
    | exit u =>
      rw [t] at d
      obtain ⟨_,_,f⟩ := Suffix.extend d (by simp)
      rw [(correct _).unique (f e z)]; rfl
    | nextW u =>
      rw [t] at d p
      obtain ⟨_,_,f⟩ := Suffix.extend d (by simp)
      rw [(correct _).unique (f e z)]
      exact ih p _

theorem mark_yes (p : Accept x) : Accept (cat x (i e)) ∨ Accept (cat x (t e)) := by
  obtain ⟨y,h⟩ := Online.complete p
  obtain ⟨a,g⟩ := h.sound
  obtain ⟨k,s,rfl⟩ := g.label
  have yes (j n) (l : j+k=2*n) : Accept (cat x (Band.tail j)) := by
    refine Online.done_iff.mpr ⟨a,?_⟩
    rw [Online.Done,g.effect,List.append_nil,Cross.shape,
        Band.next e _ j k rfl,l,Band.tail0]
    exact ⟨_,.oneEnd (Stack.zeros_hit n),Online.finish_hit _ _⟩
  rcases natCases k with ⟨j,rfl⟩|⟨j,rfl⟩
  · exact .inl (yes 0 j (by omega))
  exact .inr (yes 1 (j+1) (by omega))

theorem mark_finishes (p : Finishes x) :
    Finishes (cat x (i e)) ∨ Finishes (cat x (t e)) := by
  obtain ⟨k,b,d⟩ := p
  cases t₁ : direct k x with
  | none =>
    rw [test,t₁,count] at d
    by_cases h : probe k (capacity k) x=true
    · exact .inl (((check _ _ _).mp h).key.extend ⟨_,rfl⟩).finishes
    · simp only [if_neg h] at d
      contradiction
  | some b =>
    cases b with
    | true => exact (mark_yes ((direct_ok t₁).mp rfl)).imp verified verified
    | false => exact .inl ⟨k,false,by rw [test,direct_no t₁]⟩

theorem plain_iff (x) : Finishes x ↔ Reg (Plain (cat x (i e))) ∨ Reg (Plain (cat x (t e))) :=
  ⟨fun p => (mark_finishes p).imp plain_reg plain_reg,
   fun g => g.elim (fun h => sparse_mark (z:=i e) True.intro (sparse h))
     (fun h => sparse_mark (z:=t e) True.intro (sparse h))⟩

theorem cone_iff (x) : Finishes x ↔ ∃ z, Mark z ∧ Sparse (cat x z) := by
  constructor
  · intro p
    rcases (plain_iff x).mp p with a|a
    · exact ⟨i e,True.intro,sparse a⟩
    exact ⟨t e,True.intro,sparse a⟩
  exact fun ⟨_,h,s⟩ => sparse_mark h s

def Dense := ∀ x, ∃ y, Pre x y ∧ Sparse y

theorem dense_iff : Dense ↔ Stops := by
  constructor
  · intro h x
    obtain ⟨_,⟨z,rfl⟩,s⟩ := h (cat x (i e))
    rw [assoc] at s
    exact sparse_mark (z:=cat (i e) z) True.intro s
  exact fun f x => ⟨x,Pre.self _,sparse (plain_reg (f x))⟩

theorem all_plain : (∀ x, Reg (Plain x)) ↔ Stops := by
  constructor
  · exact fun h => dense_iff.mp (fun x => ⟨_,Pre.self _,sparse (h x)⟩)
  exact fun f x => plain_reg (f x)

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Depth
