import Decidability.M4N2.Gliders.T19M7.Depth.TriDepthSample

/-!
# Reading a full-word insertion on T19

At maximum growth all steps project through the last nonzero trit.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Depth

open W Result Joint Suffix Reverse
variable {x y z u v w a b c r s : W} {m n j k d l p q : Nat}

def flag : W → Bool
 | e => false
 | o x => flag x
 | i _ | t _ => true

def peel : W → W
 | e => e
 | o x => if flag x then o (peel x) else e
 | i x => if flag x then i (peel x) else e
 | t x => if flag x then t (peel x) else e

theorem flag_cat (x y) : flag (cat x y)=(flag x || flag y) := by
  induction x <;> simp only [cat,flag,Bool.true_or,Bool.false_or, *]

theorem flag_zeros (n) : flag (Block.zeros n e)=false := by
  induction n <;> simp only [Block.zeros,flag, *]

theorem flag_tail (k) : flag (Band.tail k)=true ∧ peel (Band.tail k)=e := by
  rcases natCases k with ⟨j,rfl⟩|⟨j,rfl⟩
  · rw [Band.tail0,peel,flag_zeros,if_neg (by decide)]; exact ⟨rfl,rfl⟩
  · rw [Band.tail1,peel,flag_zeros,if_neg (by decide)]; exact ⟨rfl,rfl⟩

theorem peel_marked (h : flag y=true) (x) : peel (cat x y)=cat x (peel y) := by
  induction x <;> simp only [cat,peel,flag_cat,Bool.or_true,if_true, *]

theorem peel_zeros (n x) : peel (cat x (Block.zeros n e))=peel x := by
  have g : peel (Block.zeros n e)=e := by
    cases n with
    | zero => rfl
    | succ n => rw [Block.zeros,peel,flag_zeros,if_neg (by decide)]
  induction x with
  | e => exact g
  | o x ih | i x ih | t x ih =>
    simp only [cat,peel,flag_cat,flag_zeros,Bool.or_false,ih]

theorem peel_tail (x k) : peel (Band.putTail x k)=x := by
  rw [Band.putTail,peel_marked (flag_tail k).1,(flag_tail k).2,cat_e]

theorem peel_pre (x) : Pre (peel x) x := by
  rcases Band.split x with ⟨m,rfl⟩|⟨u,k,rfl⟩
  · have := peel_zeros m e
    change peel (Block.zeros m e)=e at this
    rw [this]; exact Pre.empty _
  rw [peel_tail]; exact ⟨_,rfl⟩

theorem peel_up (x y) : Pre (peel x) (peel (cat x y)) := by
  rcases Band.split y with ⟨m,rfl⟩|⟨u,k,rfl⟩
  · rw [peel_zeros]; exact Pre.self _
  rw [Band.putTail,←assoc,←Band.putTail,peel_tail]
  exact (peel_pre x).thenPre ⟨_,rfl⟩

theorem straight (h : Route Takes n x y) (l : width y=width x+n) :
    Route (Band.Straight e) n x y := by
  induction h with
  | done => exact .done _
  | more d p ih =>
    have := size p
    have u := d.fits
    simp only [Fits] at u
    exact .more ⟨d,by rw [score]; omega⟩ (ih (by omega))

theorem project (h : Route Takes n x y) (l : width y=width x+n) :
    Route Takes n (peel x) (peel y) := by
  cases n with
  | zero => cases h.zero; exact .done _
  | succ n =>
    rcases Band.split x with ⟨m,rfl⟩|⟨u,k,rfl⟩
    · obtain ⟨_,d,_⟩ := h.first
      cases d.unique (Stack.zeros_hit m)
    have g := straight h l
    obtain ⟨_,_,_,f,rfl⟩ := Band.down_path (.inl rfl) g
    rwa [peel_tail,peel_tail]

theorem direct_key (p : Route Takes (n+1) x y) (a : Pre x y) : Key x := by
  obtain ⟨_,rfl⟩ := a
  exact ⟨_,_,_,_,_,.done _,Pre.self _,p⟩

theorem inserted (h : Route Takes (n+1) (cat x r) (cat x (cat s r)))
    (d : width s=n+1) : Key (cat x r) := by
  generalize he : width r=l
  induction l using Nat.strongRecOn generalizing r with
  | _ l ih =>
    have t := project h (by rw [width_cat,width_cat,width_cat]; omega)
    rcases Band.split r with ⟨m,rfl⟩|⟨u,k,rfl⟩
    · rw [←assoc,peel_zeros,peel_zeros] at t
      exact (direct_key t (peel_up x s)).extend ((peel_pre x).thenPre ⟨_,rfl⟩)
    rw [Band.total] at he
    rw [Band.putTail,←assoc,←assoc s,←assoc,←Band.putTail,←Band.putTail,peel_tail,
      peel_tail] at t
    have a := ih (width u) (by omega) t rfl
    rw [Band.putTail,←assoc]
    exact a.extend ⟨_,rfl⟩

def Pair (x y : W) (n) := x=y ∨
  ∃ a s r, x=cat a r ∧ y=cat a (cat s r) ∧ width s=n

def Witness (x) := ∃ n j y z, Route Takes n x y ∧
   Route Takes (j+1) y z ∧ Pair y z (j+1)

theorem Witness.key (p : Witness x) : Key x := by
  obtain ⟨_,_,_,_,a,b,c⟩ := p
  apply Key.before _ a
  rcases c with rfl|⟨_,_,_,rfl,rfl,l⟩
  · exact direct_key b (Pre.self _)
  exact inserted b l

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Depth
