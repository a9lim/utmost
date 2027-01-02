import Decidability.M4N2.Gliders.T19M7.Depth.TriDepthPack

/-!
# Regular expressions for bounded-depth orbits
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Depth

open W Result Joint Suffix Reverse
variable {x y z u v w a b c r s : W} {m n j k d l p q : Nat}
open Glyph
variable {f g h b₀ l₀ : Text}

theorem atom_iff (p : Entry x n f) : Entry x n g ↔ g=f :=
  ⟨fun h => h.unique p, fun t => t.symm ▸ p⟩

theorem entry_reg (x n) : Reg (Entry x n) := by
  cases t : direct n x with
  | none =>
    obtain ⟨f,p⟩ := present ((more _ _).mp t)
    exact (Reg.atom f).of_iff (fun _ => atom_iff p)
  | some b =>
    refine Reg.empty.of_iff (fun _ => ⟨fun p => ?_,False.elim⟩)
    have := (more _ _).mpr p.run
    rw [t] at this; contradiction

theorem finite_reg (p : ¬ Run n x) : Reg (Language x) := by
  refine (Reg.finite (P:=Entry x) n (fun i _ => entry_reg x i)).of_iff ?_
  intro f
  constructor
  · rintro ⟨i,t⟩
    obtain ⟨_,h⟩ := t.run
    exact ⟨i,Nat.lt_of_not_ge (fun d => p (whole h d)),t⟩
  exact fun ⟨_,_,a⟩ => ⟨_,a⟩

theorem phase (p : ∀ k, Entry x (n+q*k) (f++(times g k++h))) :
    Reg (fun a => ∃ k, Entry x (n+q*k) a) := by
  refine (ray f g h).of_iff ?_
  intro a
  exact exists_congr fun k => atom_iff (p k)

theorem dots_add (m n) : dots (m+n)=dots m++dots n := by
  induction m with
  | zero => rw [Nat.zero_add]; rfl
  | succ m ih => rw [Nat.succ_add]; exact congrArg (List.cons dot) ih

theorem dp (m q k) : dots (m+q*k)=dots m++times (dots q) k := by
  induction k with
  | zero => simp [times]
  | succ k ih =>
    rw [Nat.mul_succ,Nat.add_comm (q*k),←Nat.add_assoc]
    rw [show dots (m+q+q*k)=dots (m+q)++dots (q*k) from dots_add _ _]
    rw [show dots (m+q)=dots m++dots q from dots_add _ _]
    rw [show dots (m+q*k)=dots m++dots (q*k) from dots_add _ _] at ih
    rw [List.append_cancel_left ih,times,List.append_assoc]

theorem same_words (p : Route Takes q y y) (k) : Route Takes (q*k) y y := by
  induction k with
  | zero => exact .done _
  | succ k ih => rw [Nat.mul_succ]; exact ih.join p

theorem literal (p : Route Takes n x y) (l : 0<q) (c : Route Takes q y y) :
    Reg (Language x) := by
  refine broken (Entry x) n q l (fun i _ => entry_reg x i) ?_
  intro i d
  obtain ⟨v,t⟩ := whole c (Nat.le_of_lt d)
  let m := width x+(n+i)-width v
  have a : width x+(n+i)=width v+m := by have := size (p.join t); unfold m; omega
  apply phase (f:=pack v m) (g:=dots q) (h:=[])
  intro k
  refine ⟨v,m+q*k,?_,by omega,?_⟩
  · rw [Nat.add_assoc,Nat.add_comm i,←Nat.add_assoc]
    exact (p.join (same_words c k)).join t
  · simp only [pack,dp,List.append_nil,List.append_assoc,List.cons_append]

def many (s r : W) : Nat → W
 | 0 => r
 | k+1 => cat s (many s r k)

theorem many_pack (s r k m) :
    pack (many s r k) m=times (raw s) k++pack r m := by
  induction k with
  | zero => rfl
  | succ k ih => rw [many,pack_cat,ih,times,List.append_assoc]

theorem many_size (s r k) : width (many s r k)=width s*k+width r := by
  induction k with
  | zero => rw [many,Nat.mul_zero,Nat.zero_add]
  | succ k ih => rw [many,width_cat,ih,Nat.mul_succ]; omega

theorem Writes.rounds (p : Writes q u s) (r k) :
    Route Takes (q*k) (cat u r) (cat u (many s r k)) := by
  induction k with
  | zero => exact .done _
  | succ k ih =>
    rw [Nat.mul_succ,many]
    exact ih.join (p.suffix _)

theorem Writes.part {i : Nat} (c : Writes q u s) (l : i≤q) :
    ∃ v, width v=width u+i ∧ ∀ z, Route Takes i (cat u z) (cat v z) := by
  have t := c.1
  rw [show q=i+(q-i) by omega] at t
  obtain ⟨v,a,b⟩ := t.split
  have d := size b
  rw [width_cat,c.2] at d
  obtain ⟨k,h,f⟩ := route_lift a
  rw [show k=0 by omega] at f
  exact ⟨_,by omega,f⟩

theorem writing (p : Route Takes n x (cat u r)) (l : 0<q) (c : Writes q u s) :
    Reg (Language x) := by
  refine broken (Entry x) n q l (fun i _ => entry_reg x i) ?_
  intro i d
  obtain ⟨v,a,t⟩ := c.part (Nat.le_of_lt d)
  let m := width x+n-width (cat u r)
  apply phase (f:=raw v) (g:=raw s) (h:=pack r m)
  intro k
  refine ⟨cat v (many s r k),m,?_,?_,?_⟩
  · rw [Nat.add_assoc,Nat.add_comm i,←Nat.add_assoc]
    exact (p.join (c.rounds r k)).join (t _)
  · have := size p
    unfold m
    rw [width_cat] at this
    rw [width_cat,many_size,c.2,width_cat]; omega
  · rw [pack_cat,many_pack]

theorem Key.reg (g : Key x) : Reg (Language x) := by
  obtain ⟨n,j,y,p,c|⟨u,s,⟨r,rfl⟩,c⟩⟩ := g.standard
  · exact literal p (Nat.succ_pos _) c
  exact writing p (Nat.succ_pos _) c

theorem reg_iff (x) : Reg (Language x) ↔ Finishes x := by
  refine ⟨from_reg,?_⟩
  rintro ⟨k,b,t⟩
  cases a : direct k x with
  | some c =>
    apply finite_reg (n:=k)
    rw [←more,a]; intro h; contradiction
  | none =>
    rw [test,a,count] at t
    by_cases h : probe k (capacity k) x=true
    · exact ((check _ _ _).mp h).key.reg
    simp only [if_neg h] at t
    contradiction

def Regular := ∀ x, Reg (Language x)

theorem regular_iff : Regular ↔ Stops :=
  ⟨fun p x => from_reg (p x),fun p x => (reg_iff _).mpr (p x)⟩

theorem regular_decider (h : Regular) :
    Utmost.MachineDecidedBy Live.T19Machine
      (Live.decider (checks (orbit_test (oracle (regular_iff.mp h))))) :=
  decided (regular_iff.mp h)

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Depth
