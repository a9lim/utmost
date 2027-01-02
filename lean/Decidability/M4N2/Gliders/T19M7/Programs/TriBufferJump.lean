import Decidability.M4N2.Gliders.T19M7.Programs.TriBufferLoss

/-!
# One negative hit supplies a whole positive prefix

A hit with positive even loss reaches the next forced positive
boundary event. A one-unit test shift recovers every subsequent
negative record from this same site.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Buffer

open Utmost W Result Joint Suffix Budget Engine Engine.State Tiles.Golden.TriPos

variable {b c a x y z r : W} {v u : Tri.Result} {m n j k : Nat}
  {p q w l s : Word} {f g h : Engine.Pair} {t₁ t₂ : Engine.State}
open Travel
variable {d u' : Nat}
variable {f₀ g₀ : Engine.Pair} {l₀ : Nat}

def Record (f : Engine.Pair) (d : Nat) (s : Word) :=
  Trace e f (callT e,s) ∧ total f=total (callT e,s)+d

theorem Record.unique (p : Record f m s) (q : Record f n w) : m=n ∧ s=w := by
  obtain ⟨a,b⟩ := p
  obtain ⟨c,d⟩ := q
  cases End.join a c (.empty _) (.empty _)
  exact ⟨by omega,rfl⟩

theorem Record.clean (p : Record f k s) : f.1≠go hit :=
  mt (untouched p.1).mp (by simp)

theorem Record.move (p : Record f k s) (b x : W) :
    Trace b (Travel.grow f x) (callT (asc b k x),s) := by
  obtain ⟨r,d,h⟩ := p.1.lift
  have := p.2
  rw [show k=r by omega]
  exact h _ _

theorem grow_nil (f : Engine.Pair) : Travel.grow f e=f := by
  obtain ⟨c,w⟩ := f
  cases c with
  | callT => simp only [Travel.grow,addData,cat_e]
  | go u => cases u <;> simp only [Travel.grow,addData,add,cat_e]

theorem Record.visit (p : Record f k s) :
    Trace (i e) f (callT (Short.pad k),s) := by
  have t := p.move (i e) e
  rw [grow_nil] at t
  exact t

theorem asc_next (x y : W) (k) : asc e k (cat (i x) y) = cat (asc e k (i x)) y := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [asc,asc,ih]
    rcases natCases k with ⟨j,rfl⟩|⟨j,rfl⟩
    · rw [Block.even_on_i]; rfl
    · rw [asc,Block.even_on_i]; rfl

theorem asc_pad (n k : Nat) : asc e (k+1) (pad (n+1))=cat (Band.tail k) (pad n) := by
  rw [Nat.add_comm k 1,asc_add]
  change asc e k (shift (pad (n+1)))=_
  rw [spend]
  exact asc_next e _ _

theorem asc_first (k) : asc e (k+1) (pad 0)=Band.tail k := by
  rw [Nat.add_comm k 1,asc_add]; rfl

theorem tail_plus (k) : Short.pad (k+1)=Band.tail k := by
  rcases natCases k with ⟨j,rfl⟩|⟨j,rfl⟩
  · rw [Short.padOdd,Band.tail0]
  · rw [Short.padEven,Band.tail1]

def site (k : Nat) (s : Word) : Engine.Pair := (callT (Band.tail k),s)

theorem Record.receipt (p : Record f (k+1) s) :
    Trace (i e) f (site k s) ∧ total (site k s)=total f+1 := by
  refine ⟨by rw [site,←tail_plus]; exact p.visit,?_⟩
  have a := p.2
  simp only [site,total,mass,width,Band.size] at a ⊢
  omega

theorem Record.first (p : Record f (k+1) s) : Trace e (load f 0) (site k s) := by
  have t := p.move e (pad 0)
  rw [asc_first] at t
  exact t

theorem Record.next (p : Record f (k+1) s) (n) :
    Trace e (load f (n+1)) (load (site k s) n) := by
  have t := p.move e (pad (n+1))
  rw [asc_pad] at t
  exact t

theorem Record.after (p : Record f (k+1) s) :
    Record (load f 0) (m+1) w ↔ Record (site k s) m w := by
  have t := p.receipt.2
  have e := weight p.clean 0
  constructor
  · rintro ⟨a,d⟩
    refine ⟨?_,by omega⟩
    rcases p.first.aligned a with u|u
    · exact u
    rw [←(End.empty w).unique u]
    exact .same _
  · rintro ⟨a,d⟩
    exact ⟨p.first.join a,by omega⟩

theorem Record.same (p : Record f (k+1) s) (n) :
    Record (load f (n+1)) m w ↔ Record (load (site k s) n) m w := by
  have t := p.receipt.2
  have b := weight p.clean (n+1)
  have e := weight (f:=site k s) (by simp [site]) n
  constructor
  · rintro ⟨a,d⟩
    refine ⟨?_,by omega⟩
    rcases (p.next n).aligned a with u|u
    · exact u
    rw [←(End.empty w).unique u]
    exact .same _
  · rintro ⟨a,d⟩
    exact ⟨(p.next n).join a,by omega⟩

theorem Record.propagate (p : Record f (k+1) s) :
    Blank f ↔ Blank (site k s) := p.receipt.1.blank

theorem Record.zero (p : Record f 0 s) : Done f 0 := by
  refine ⟨_,p.visit,.empty _,?_⟩
  have := p.2
  change total (callT e,s)=_
  omega

theorem Record.odd (p : Record f (2*j+1) s) : Done f 1 := by
  have t := p.visit
  rw [Short.padOdd] at t
  have y : ∀ l w, Trace (i e) (callT (Block.zeros l e),w) (callT e,put O (2*l) w) := by
    intro l
    induction l with
    | zero => exact fun _ => .same _
    | succ l ih =>
      intro w
      rw [Block.zeros,Nat.mul_succ,put_add]
      exact .more (.zero _ _) (ih _)
  refine ⟨_,(t.last (.one _ _)).join (y j _),.empty _,?_⟩
  have d := p.2
  simp only [total,mass,width,List.length_cons,length_put] at d ⊢
  omega

theorem earlier (a : Trace b f g) (p : End h) (t : Trace b f h) : Trace b g h := by
  rcases a.aligned t with r|r
  · exact r
  rw [←p.unique r]
  exact .same _

theorem jump_cost (p : Record f (k+1) s) :
    Done f d ↔ ∃ j, d=j+1 ∧ Done (site k s) j := by
  obtain ⟨t,a⟩ := p.receipt
  constructor
  · rintro ⟨h,u,r,z⟩
    have q := earlier t r u
    have := q.mono
    exact ⟨d-1,by omega,_,q,r,by omega⟩
  · rintro ⟨_,rfl,_,u,r,z⟩
    exact ⟨_,t.join u,r,by omega⟩

theorem marker (k s) : ¬Done (site (2*k+1) s) 0 := by
  rintro ⟨h,t,p,d⟩
  rw [site,Band.tail1] at t d
  have b := (Hop.marker (b:=i e) (Block.zeros k e) s)
  have := spill_incr (f:=(callT (W.t (Block.zeros k e)),s)) ⟨k,rfl⟩ b
  have := (earlier b.trace p t).mono
  omega

theorem ends_soon (p : Trace e f (go v,[])) :
    Done f 0 ∨ Done f 1 := by
  obtain ⟨j,a,q⟩ := p.lift
  have h := q (i e) e
  rw [grow_nil] at h
  have t := h.mono
  have l := Budget.asc_width j
  have u : total (Travel.grow (go v,[]) (asc (i e) j e)) ≤ total f+1 := by
    cases v with
    | hit => simp only [Travel.grow,addData,add,total,mass,score,List.length_nil]; omega
    | nextW | exit =>
      rw [grow_weight (by simp)]
      omega
  by_cases z : total (Travel.grow (go v,[]) (asc (i e) j e))=total f
  · exact .inl ⟨_,h,.data _,z⟩
  exact .inr ⟨_,h,.data _,by omega⟩

def Active (f : Engine.Pair) := ∃ k s, Record f (2*k+2) s

theorem first_split (f) : Done f 0 ∨ Done f 1 ∨ Active f := by
  obtain ⟨g,t,h⟩ := negative f
  cases h with
  | data =>
    rcases ends_soon t with p|p
    · exact .inl p
    · exact .inr (.inl p)
  | hit w =>
    have u := (untouched t).mpr rfl
    have d : End f := by change End (f.1,f.2); rw [u]; exact .hit _
    exact .inl ⟨_,.same _,d,rfl⟩
  | empty s =>
    obtain ⟨k,l,_⟩ := t.lift
    have r : Record f k s := ⟨t,l⟩
    rcases natCases k with ⟨j,rfl⟩|⟨j,rfl⟩
    · cases j with
      | zero => exact .inl r.zero
      | succ j => rw [Nat.mul_succ] at r; exact .inr (.inr ⟨_,_,r⟩)
    exact .inr (.inl r.odd)

theorem twice (p : Active f) (a : Done f d) : 2≤d := by
  obtain ⟨_,_,p⟩ := p
  obtain ⟨j,rfl,q⟩ := (jump_cost p).mp a
  cases j with
  | zero => exact (marker _ _ q).elim
  | succ => omega

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Buffer
