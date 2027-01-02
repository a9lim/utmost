import Decidability.M4N2.Gliders.T19M7.Seeds.TriSeedLength

/-!
# The exact executable first return

Write 1, the blocks 00, 11 or 011 in reverse trit order, and 0 1^j 0.
The M7 first return in T19 coordinates, when present, is 1 Y 0^d 1.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Seed

open Double Double.Seven Lap
variable {m n j k a b d r s p q z : Nat}
local notation "F" => Double.Seven.B

open W Suffix
variable {x y : W} {w u : Word}

def low : W → Word → Word
 | e, v => v
 | o x, v => low x (O::O::v)
 | i x, v => low x (I::I::v)
 | t x, v => low x (O::I::I::v)

def input (x : W) (j : Nat) : Word := I::low x (O::put I j [O])

def fill (w : Word) (k : Nat) := w++put O (k-w.length) []
def output (w : Word) (k : Nat) := I :: (fill w k ++ [I])

theorem lenLow (x u) : (low x u).length=width x+u.length := by
  induction x generalizing u <;> simp only [low,List.length_cons,width, *] <;> omega

theorem lenInput (x j) : (input x j).length=width x+3+j := by
  simp only [input,lenLow,length_put,List.length_cons,List.length_nil]; omega

theorem low_mask (x u) : mask (low x u)=pack x (mask u) := by
  induction x generalizing u with
  | e => rfl
  | o x ih | i x ih | t x ih =>
    simp only [low,ih,pack,mo,mi,Double.Seven.start]
    congr 1 <;> omega

theorem pack_more (x n a) : pack x (n+a)=pack x n + 2^width x*a := by
  induction x generalizing n a with
  | e => simp [pack,width]
  | o x ih =>
    rw [pack,pack,show 4*(n+a)+3=4*n+3+4*a by omega,ih,width,Nat.pow_add,Nat.mul_assoc]
  | i x ih =>
    rw [pack,pack,Nat.mul_add,ih,width,Nat.pow_add,Nat.mul_assoc]
  | t x ih =>
    rw [pack,pack,show 8*(n+a)+1=8*n+1+8*a by omega,ih,width,Nat.pow_add,Nat.mul_assoc]

theorem start_input (x j) :
    Double.Seven.start (input x j)=code x+2^(width x+3+j) := by
  rw [input,Double.Seven.start,mi,Double.Seven.start,low_mask,mo,Double.Seven.start,maskOnes,
    show mask [O]=1 by rfl,Nat.mul_one,Nat.add_comm _ 1,pack_more,code,
    Nat.pow_add,Nat.pow_add,Nat.mul_assoc,Nat.mul_left_comm (2^width x) 2,
    Nat.mul_left_comm (2^width x) (2^3)]
  omega

theorem c_pad (w k) : Double.c (w++put O k [])=Double.c w := by
  induction w with
  | nil => exact Double.zeros _
  | cons j w ih =>
    rcases bit j with rfl|rfl <;> simp only [List.cons_append,Double.co,Double.ci,ih]

theorem fill_len (l : w.length≤k) : (fill w k).length=k := by
  rw [fill,List.length_append,length_put,List.length_nil]; omega

theorem fill_mask (l : w.length≤k) : mask (fill w k)=2^k-Double.c w := by
  have t := Double.Seven.sum (fill w k)
  rw [fill_len l,fill,c_pad] at t
  unfold fill; omega

theorem out_mask (l : w.length≤k) : mask (output w k)=2*(2^k-Double.c w) := by
  rw [output,mi,Double.Seven.start,Travel.mask_app,fill_mask l,
    show mask [I]=0 by rfl,Nat.mul_zero,Nat.add_zero]

theorem probe_iff (x j) :
    (∃ w, Space.probe (input x j) 0=some w) ↔ j%2=1 ∧ Online.Done x (j+1) := by
  rw [← blanks,← start_input]
  cases t : Space.probe (input x j) 0 with
  | none => rw [(no_return _).mpr t]; simp
  | some _ => exact iff_of_true ⟨_,rfl⟩ (returned t).2

theorem output_eq (h : Online.History x w) (a : j%2=1) (l : w.length≤width x+3+j) :
    Space.probe (input x j) 0=some (output w (width x+3+j)) := by
  have f : (width x+3+j)%2=width x%2 := by omega
  have g : 0<F (code x+2^(width x+3+j)) :=
    (read_length (room (by omega))).mpr ⟨f,w,h,l⟩
  have t := answer h (room (by omega)) f
  rw [← start_input] at g t
  cases r : Space.probe (input x j) 0 with
  | none => rw [(no_return _).mpr r] at g; contradiction
  | some y =>
    have u := (returned r).1
    have d := Space.prefix_cost _ (show Control.prefixJ (input x j).length (input x j)=some y by
      simpa only [Space.probe,put,Nat.add_zero,List.append_nil] using r)
    rw [lenInput] at d
    congr 1
    apply Travel.mask_equal
    · simp only [output,List.length_cons,List.length_append,fill_len l,List.length_nil]
      omega
    · rw [← u,t,out_mask l]

theorem first_return (x j u) :
    Space.probe (input x j) 0=some u ↔ j%2=1 ∧ ∃ w, Online.History x w ∧
      w.length≤width x+3+j ∧ u=output w (width x+3+j) := by
  constructor
  · intro p
    have a := (returned p).2
    rw [start_input,read_length (room (by omega))] at a
    obtain ⟨f,w,h,l⟩ := a
    exact ⟨by omega,_,h,l,Option.some.inj (p.symm.trans (output_eq h (by omega) l))⟩
  · rintro ⟨a,_,h,l,rfl⟩
    exact output_eq h a l

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Seed
