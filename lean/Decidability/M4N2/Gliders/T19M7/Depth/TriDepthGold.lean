import Decidability.M4N2.Gliders.T19M7.Depth.TriDepthErase

/-!
# Exact scalar differences for concatenated trit words on T19
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Depth

open W Result Joint Suffix Reverse Rays Tiles.Golden
variable {x y z u v w a b c r s : W} {m n j k d l p : Nat} {t₁ : Result}

def powQ (n : Nat) : Nat → Nat
 | 0 => n
 | k+1 => q (powQ n k)

theorem twice (n : Nat) : q (q n)=n+q n := by
  have t := qq n
  have s := oneq n
  unfold Tiles.Golden.B at t
  omega

theorem on_lo (n : Nat) : lo n=q (q n)+1 ∧ q (lo n)=q (q (q n))+2 := by
  have := qq n
  have := onelo n
  rw [qlo]
  exact ⟨by omega,(qq _).symm⟩

theorem on_hi (n : Nat) : hi n=q (q n)+2 ∧ q (hi n)=q (q (q n))+3 := by
  have d := ac n
  unfold Tiles.Golden.B at d
  change Tiles.Golden.A (hi n)=_ at d
  have t := oneq (hi n)
  have := oneq n
  rw [twice (q n),twice n]
  exact ⟨by rw [←twice]; exact (qq _).symm, by omega⟩

theorem on_lock (n : Nat) :
    lock n=q (q (q n))+3 ∧ q (lock n)=q (q (q (q n)))+5 := by
  have t := (on_lo n).1
  have r := (on_lo n).2
  rw [qlock,(on_hi _).1,twice (lo n),twice (q (q n))]
  exact ⟨(on_hi n).2,by omega⟩

theorem on_flat (n) : flat n=q (q n)+3 := by rw [flat,af,←qq]
theorem on_core (n) : Rays.core n=q (q (q n))+4 := by
  have := (on_hi n).2
  have := oneq (hi n)
  change Tiles.Golden.A (hi n)=_
  omega

theorem powQ_add (x i j) : powQ x (i+j)=powQ (powQ x i) j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [←Nat.add_assoc,powQ,ih,powQ]

theorem q3 (n) : q (q (q n))=q n+(n+q n) := by rw [twice (q n),twice]
theorem q4 (n) : q (q (q (q n)))=n+q n+(q n+(n+q n)) := by
  rw [twice (q (q n)),q3,twice]

theorem powQ_01 (x z) :
    value (cat x z)=value x+powQ (value z) (width x) ∧
    q (value (cat x z))=q (value x)+q (powQ (value z) (width x)) := by
  induction x with
  | e => rw [cat,value,q_zero,Nat.zero_add,Nat.zero_add]; exact ⟨rfl,rfl⟩
  | o x h | i x h | t x h =>
    have := h.1
    have := h.2
    simp only [cat,value,width,powQ]
    first
    | rw [(on_lo _).2,(on_lo _).2,(on_lo _).1,(on_lo _).1]
    | rw [(on_hi _).2,(on_hi _).2,(on_hi _).1,(on_hi _).1]
    | rw [(on_lock _).2,(on_lock _).2,(on_lock _).1,(on_lock _).1]
    repeat rw [q4]
    repeat rw [q3]
    repeat rw [twice]
    constructor <;> omega

theorem powQ_cat (x z k) :
    powQ (value (cat x z)) k=powQ (value x) k+powQ (value z) (width x+k) := by
  induction k using Nat.strongRecOn with
  | _ k ih =>
    match k with
    | 0 => exact (powQ_01 _ _).1
    | 1 => exact (powQ_01 _ _).2
    | k+2 =>
      have t (n j) : powQ n (j+2)=powQ n j+powQ n (j+1) := twice _
      rw [t,t,←Nat.add_assoc,t (value z),ih k (by omega),ih (k+1) (by omega),←Nat.add_assoc (width x)]
      omega

def codeN (x) := Rays.core (value x)
def dec (x) := codeN x-f (codeN x)

theorem code_cat (x z) :
    codeN (cat x z)=codeN x+powQ (value z) (width x+3) := by
  rw [codeN,on_core,codeN,on_core]
  have g := powQ_cat x z 3
  change q (q (q (value (cat x z))))=q (q (q (value x)))+_ at g
  omega

theorem num_cat (h : t₁≠hit) (z) :
    number (add t₁ z)=number t₁+powQ (value z) (score t₁+2) := by
  cases t₁ with
  | hit => contradiction
  | exit y => exact code_cat y z
  | nextW y =>
    rw [add,number,number,on_flat,on_flat,score]
    have g := powQ_cat y z 2
    change q (q (value (cat y z)))=q (q (value y))+_ at g
    omega

theorem powQ_val (k z) : value (asc e k z)=powQ (value z) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [asc,shift_value,ih,powQ]

theorem dec_data (p : H x t₁) (h : t₁≠hit) (z) : dec (cat x z)=dec x := by
  obtain ⟨k,d,b⟩ := Suffix.extend p h
  have t := H.num (b e z)
  rw [num_cat h,powQ_val,←powQ_add,show k+(score t₁+2)=width x+3 by omega] at t
  change f (codeN (cat x z))=_ at t
  rw [dec,dec,t,code_cat]
  have g := p.num
  change f (codeN x)=_ at g
  rw [g,Nat.add_sub_add_right]

theorem phi_q (k) : phi k≤q k := by
  have := phi_lt (Nat.lt_succ_self k)
  rw [phi_next] at this
  have := oneq k
  omega

theorem phi_entry (h : n≤powQ m j) : phi n≤powQ m (j+1) :=
  Nat.le_trans (phi_le h) (phi_q _)

theorem G_entry (h : n≤powQ m j) : G n≤powQ m (j+1) :=
  phi_entry (Nat.le_trans (f_le _) h)

theorem hit_bound (p : H x hit) (z) :
    f (codeN (cat x z)) ≤ powQ (value z) (width x+3) := by
  generalize he : hit=u at p
  induction p generalizing z with
  | endWord =>
    change f (Rays.core (value z)) ≤ q (q (q (value z)))
    by_cases h : 0 < f (Rays.core (value z))
    · have := five h
      have := on_core (value z)
      omega
    omega
  | marker | zeroMore | oneExit => contradiction
  | @zeroEnd x _ ih =>
    rw [cat,codeN,value,f_lo,width]
    rw [show width x+2+3=width x+3+1+1 by omega]
    exact G_entry (G_entry (ih z he))
  | @oneEnd x _ ih =>
    rw [cat,codeN,value,f_hi,width]
    rw [show width x+2+3=width x+3+1+1 by omega]
    exact G_entry (phi_entry (ih z he))
  | @zeroExit x u v h _ _ ih =>
    obtain ⟨k,d,g⟩ := Suffix.extend h (by simp)
    rw [score] at d
    have a := H.num (g e z)
    rw [add,number] at a
    have b := ih (asc e k z) he
    rw [codeN,cat,value,f_hi,powQ_val,←powQ_add,width] at b
    rw [codeN,cat,value,f_lo,a,width]
    rwa [show width x+2+3=k+(width u+2+3) by omega]
  | @oneMore x u v h _ _ ih =>
    cases v <;> try contradiction
    obtain ⟨k,d,g⟩ := Suffix.extend h (by simp)
    rw [score] at d
    have a := H.num (g e z)
    rw [add,number] at a
    have b := phi_entry (ih (asc e k z) rfl)
    rw [powQ_val,←powQ_add] at b
    rw [codeN,cat,value,f_hi,G,G,a,(sides _).1,width]
    rw [show width x+2+3=k+(width u+3)+1 by omega]
    exact b

theorem dec_hit (p : H x hit) : dec x=codeN x := by
  have g : f (codeN x)=0 := p.num
  rw [dec,g,Nat.sub_zero]

theorem dec_cut (x z) : dec x=min (dec (cat x z)) (codeN x) := by
  obtain ⟨v,p⟩ := solve x
  by_cases d : v=hit
  · subst v
    rw [dec_hit p]
    have := hit_bound p z
    have := code_cat x z
    rw [dec]; omega
  rw [dec_data p d]
  exact (Nat.min_eq_left (Nat.sub_le _ _)).symm

theorem hit_cut (x z) : H x hit ↔ codeN x≤dec (cat x z) := by
  obtain ⟨v,p⟩ := solve x
  have g := dec_cut x z
  rw [show codeN x≤dec (cat x z) ↔ dec x=codeN x by constructor <;> omega]
  refine ⟨dec_hit,?_⟩
  intro t
  cases v with
  | hit => exact p
  | nextW u | exit u =>
    have g : f (codeN x)=_ := p.num
    have := coreHi (value x)
    change 2<codeN x at this
    have := coreHi (value u)
    have := flatHi (value u)
    rw [number] at g
    rw [dec] at t
    exfalso; omega

theorem read_dec (p : Takes x y) (a : Pre u x) :
    Pass u ↔ dec x<codeN u := by
  obtain ⟨z,rfl⟩ := a
  constructor
  · rintro ⟨v,h⟩
    exact Nat.lt_of_not_ge (fun d => by cases h.unique ((hit_cut _ _).mpr d))
  · intro l
    obtain ⟨v,t⟩ := solve u
    cases v with
    | hit => exact (Nat.not_lt_of_ge ((hit_cut _ _).mp t) l).elim
    | nextW v => exact ⟨_,t⟩
    | exit v =>
      obtain ⟨_,_,f⟩ := Suffix.extend t (by simp)
      cases p.unique (f e z)

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Depth
