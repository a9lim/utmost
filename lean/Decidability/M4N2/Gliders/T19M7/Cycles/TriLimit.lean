import Decidability.M4N2.Gliders.T19M7.Readers.TriBudget

/-!
# The cost of reaching a boundary twice

If the T19 call hits, a data return at the M7 endpoint takes at least
two units of extra growth. This gives a total test for small positive
returns, even where unrestricted evaluation could diverge.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Short

open W Result Joint Suffix Budget Tiles.Golden.TriPos

variable {x a b y z : W} {v u : Tri.Result} {m n j k : Nat}

def pad (k : Nat) := asc (i e) k e

theorem padOdd (n : Nat) : pad (2*n+1) = i (Block.zeros n e) := by
  rw [pad,show 2*n+1=1+2*n by omega,asc_add]
  exact Block.even_on_i _ _ _

theorem padEven (n : Nat) : pad (2*n+2) = t (Block.zeros n e) := by
  change push (pad (2*n+1)) = _
  rw [padOdd]; rfl

theorem outside (p : PCall (pad k) v) (d : v≠hit) :
    k+2 < score v := by
  cases k with
  | zero => exact (d (p.unique .endWord)).elim
  | succ k =>
    rcases natCases k with ⟨n,rfl⟩|⟨n,rfl⟩
    · rw [padOdd] at p
      exact (d (p.unique (.oneEnd (zero_hit n)))).elim
    · rw [padEven] at p
      rw [p.unique (.marker _),score,width,width_first]; omega

theorem nonzero (p : PCall (o x) v) (d : v ≠ hit) :
    ∃ r, PCall x r ∧ r ≠ hit ∧ score r+2 ≤ score v := by
  cases p with
  | zeroEnd => contradiction
  | zeroMore x =>
    refine ⟨_,x,by simp,?_⟩
    rename_i z
    have := growth z
    have := growth (push z)
    simp only [score]; omega
  | @zeroExit _ z _ a b =>
    refine ⟨_,a,by simp,?_⟩
    have := call_score b d
    simp only [score,width] at *; omega

theorem nonone (p : PCall (i x) v) (d : v ≠ hit) :
    ∃ r, PCall x r ∧ r ≠ hit ∧ score r+2 ≤ score v := by
  cases p with
  | oneEnd => contradiction
  | @oneExit _ z a =>
    refine ⟨_,a,by simp,?_⟩
    have := growth z
    simp only [score,width]; omega
  | @oneMore _ z v a b =>
    have u : v ≠ hit := by rintro rfl; exact d rfl
    refine ⟨_,a,by simp,?_⟩
    have := call_score b u
    rw [turn_score u,score]; omega

theorem transfer (h : H x u) (d : u ≠ hit) (k) :
    ∃ j, width x + k + 1 = score u + j ∧
      PCall (cat x (pad k)) (add u (pad j)) := by
  obtain ⟨l,m,f⟩ := extend h d
  exact ⟨k+l,by omega,by rw [pad,pad,asc_add]; exact f _ _⟩

theorem beyond (h : H x hit) (p : PCall (cat x (pad k)) v) (d : v≠hit) :
    width x+k+2 < score v := by
  generalize he : hit = u at h
  induction h generalizing k v with
  | endWord => rw [width,Nat.zero_add]; exact outside p d
  | marker | zeroMore | oneExit => contradiction
  | zeroEnd _ ih =>
    obtain ⟨r,a,b,c⟩ := nonzero p d
    have := ih a b rfl
    rw [width]; omega
  | oneEnd _ ih =>
    obtain ⟨r,a,b,c⟩ := nonone p d
    have := ih a b rfl
    rw [width]; omega
  | @zeroExit x z u h _ _ ih =>
    obtain ⟨j,r,f⟩ := transfer h (by simp) k
    change PCall _ (exit (cat z (pad j))) at f
    cases p with
    | zeroMore g | zeroEnd g => cases f.unique g
    | zeroExit g t =>
      cases f.unique g
      have := ih (k := j) t d he
      simp only [score,width] at r this ⊢
      omega
  | @oneMore x z u h _ _ ih =>
    cases u <;> try contradiction
    obtain ⟨j,r,f⟩ := transfer h (by simp) k
    change PCall _ (nextW (cat z (pad j))) at f
    cases p with
    | oneExit g | oneEnd g => cases f.unique g
    | @oneMore _ w v g t =>
      cases f.unique g
      have dv : v≠ hit := by rintro rfl; exact d rfl
      have := ih (k := j) t dv rfl
      rw [turn_score dv]
      simp only [score,width] at r this ⊢
      omega

def limited (x : W) (k : Nat := 0) : Tri.Result :=
  let v := play x
  add v (pad (width x+k+1-score v))

theorem bounded (d : play x≠hit) (k) :
    PCall (cat x (pad k)) (limited x k) ∧ limited x k ≠ hit ∧
      score (limited x k) ≤ width x+k+2 := by
  obtain ⟨j,r,h⟩ := transfer (correct x) d k
  rw [limited,show width x+k+1-score (play x)=j by omega]
  have z : width (pad j) ≤ j+1 := asc_width _
  refine ⟨h,?_,?_⟩
  · cases e' : play x <;> simp only [e',add] at d ⊢ <;> simp_all
  · cases e' : play x <;> simp only [e',score,add,width_cat] at r ⊢ <;> omega

theorem decideLimited (d : v≠hit) :
    limited x k = v ↔ PCall (cat x (pad k)) v ∧ score v ≤ width x+k+2 := by
  by_cases f : play x=hit
  · have m : limited x k=hit := by rw [limited,f,add]
    rw [m]
    constructor
    · exact fun a => (d a.symm).elim
    · rintro ⟨a,r⟩
      exact False.elim ((Nat.not_lt.mpr r) (beyond (f ▸ correct x) a d))
  · have g := bounded f k
    exact ⟨fun e => e ▸ And.intro g.1 g.2.2, fun ⟨h,_⟩ => g.1.unique h⟩

theorem low (d : v≠hit) (small : score v ≤ width x+2) :
    limited x = v ↔ PCall x v := by
  have t := decideLimited (x:=x) (k:=0) d
  change _ ↔ PCall (cat x e) v ∧ _ at t
  rwa [cat_e, and_iff_left small] at t

theorem self (x : W) :
    PCall x (nextW (i x)) ↔ limited x = nextW (i x) :=
  (low (by simp) (Nat.le_refl _)).symm

/-- A return with exactly one turn pending around the cycle can either
come immediately or pass through an initial zero once. -/
def Around (x : W) : Prop :=
  PCall x (nextW (i x)) ∨
    ∃ y, PCall x (nextW (o y)) ∧ PCall y (exit x)

def test (x : W) : Bool :=
  match limited x with
  | nextW (i y) => decide (y=x)
  | nextW (o y) => decide (limited y = exit x)
  | _ => false

theorem couple (p : PCall x (nextW (o y))) (q : PCall y (exit x)) :
    limited x = nextW (o y) ∧ limited y = exit x := by
  have a := call_score p (by simp)
  have f := call_score q (by simp)
  simp only [score,width] at a f
  exact ⟨(low (by simp) (by simp only [score,width]; omega)).mpr p,
    (low (by simp) (by simp only [score]; omega)).mpr q⟩

theorem always (g : limited x = v) (d : v≠hit) : PCall x v := by
  have p := ((decideLimited (k:=0) d).mp g).1
  change PCall (cat x e) v at p
  rwa [cat_e] at p

theorem test_iff (x : W) : test x = true ↔ Around x := by
  constructor
  · rw [test]
    split <;> try simp
    · rename_i y h
      rintro rfl
      exact .inl ((self _).mpr h)
    · rename_i y h
      exact fun q => .inr ⟨_,always h (by simp),always q (by simp)⟩
  · rintro (p | ⟨y,p,q⟩)
    · rw [test,(self _).mp p]; simp
    · obtain ⟨a,b⟩ := couple p q
      rw [test,a]; simp [b]

def Phase (x z : W) : Prop :=
  z = i x ∨ ∃ y, PCall x (nextW (o y)) ∧ PCall y (exit x) ∧ z = o y

theorem excluded (h : Around x) (g : PCall z v) (f : Phase x z) : False := by
  induction g with
  | endWord | marker => rcases f with p | ⟨_,_,_,p⟩ <;> contradiction
  | zeroEnd p | zeroMore p =>
    rcases f with p | ⟨_,_,q,e'⟩
    · contradiction
    · cases e'; cases p.unique q
  | zeroExit p _ _ ih =>
    rcases f with a | ⟨_,_,q,e'⟩
    · contradiction
    · cases e'; cases p.unique q; exact ih (.inl rfl)
  | oneEnd p | oneExit p =>
    rcases f with e' | ⟨_,_,_,e'⟩
    · cases e'
      rcases h with q | ⟨_,q,_⟩ <;> cases p.unique q
    · contradiction
  | oneMore p _ _ ih =>
    rcases f with e' | ⟨_,_,_,e'⟩
    · cases e'
      rcases h with q | ⟨y,q,r⟩
      · cases p.unique q; exact ih (.inl rfl)
      · cases p.unique q; exact ih (.inr ⟨_,q,r,rfl⟩)
    · contradiction

theorem loop (h : Around x) : ¬ PCall (i x) v :=
  fun g => excluded h g (.inl rfl)

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Short
