import Decidability.M4N2.Gliders.T19M7.Cycles.TriRotate
import Decidability.M4N2.Gliders.T19M7.Arithmetic.M7Fixed

/-!
# Where to look for new fixed points of M7

A loop on a shortest binary representation pins down a unique repeated
trit call. Its weighted size is exactly the bit length minus one.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Travel

open Utmost W Result Joint Suffix Budget Engine Engine.State Tiles.Golden.TriPos

variable {b c a x y z r : W} {v u : Tri.Result} {m n j k : Nat}
  {p q w l s : Word} {f g h : Engine.Pair} {t₁ t₂ : Engine.State}

open Double.Seven

def code (j : Nat) : Word :=
  I :: O :: O :: O :: O :: I :: O :: O :: O :: I :: put O (2*j+1) [I]

theorem code_value (j : Nat) :
    Double.Seven.start (code j ++ [O]) = root j := by
  rw [← frame]
  have h : Sister.frame (code j ++ [O]) = M7.key j [] := by
    simp only [code,List.cons_append,Control.put_append,Sister.frame,Sister.flip,List.map_cons,
      List.nil_append]
    have f := Sister.flip_o (2*j+1) [I,O]
    unfold Sister.flip at f
    rw [f]
    rfl
  rw [h]; rfl

theorem code_reads (j : Nat) : Full (code j) (exit (i (Short.known j))) := by
  apply Suffix.Run.one
  apply Suffix.Run.zero (.skip _)
  apply Suffix.Run.zero (.skip _)
  apply Suffix.Run.zero (.skip _)
  apply Suffix.Run.zero (.skip _)
  apply Suffix.Run.one
  apply Suffix.Run.zero (.work (.marker _))
  apply Suffix.Run.zero (.work (.marker _))
  apply Suffix.Run.zero (.work (.marker _))
  apply Suffix.Run.one
  simp only [turn]
  rw [Cross.ticks,show 2*j+1=1+2*j by omega,asc_add]
  change Suffix.Run (jump (i e))
    (nextW (asc (i e) (2*j) (i (Short.known 0)))) [I] _
  rw [Block.even_on_i]
  exact .one (.nil _)

theorem code_wave (j : Nat) : wave (code j ++ [O]) := by
  rw [wave_iff,code_value]
  exact ⟨root_pos _,fixed _⟩

theorem code_only (g : wave (w++[O])) (h : Full w (exit (i (Short.known j)))) :
    Double.Seven.start (w++[O])=root j := by
  rw [unique g h (code_wave j) (code_reads j),code_value]

theorem trim (w : Word) (h : 0 < mask w) : ∃ v, mask w=mask (v++[O]) := by
  rcases Space.last_cell w with rfl|⟨w,b,rfl⟩
  · exact False.elim (Nat.lt_irrefl 0 h)
  ·
    rcases bit b with rfl|rfl
    · exact ⟨_,rfl⟩
    · rw [mask_app,show mask [I]=0 by rfl,Nat.mul_zero,Nat.add_zero] at h ⊢
      exact trim w h
termination_by w.length
decreasing_by simp_all

theorem canonical (p : 0<n) (h : Double.Seven.B n=n) :
    ∃ w, n=Double.Seven.start (w++[O]) ∧ wave (w++[O]) := by
  obtain ⟨k,rfl,_⟩ := fixed_pair p h
  have t : mask (Sister.flip (Double.bits (2*k) (2*k)))=2*k := by
    rw [mask,Sister.flip_twice,digits (Nat.le_refl _)]
  obtain ⟨w,d⟩ := trim _ (by rw [t]; omega)
  have f : 4*k=Double.Seven.start (w++[O]) := by rw [Double.Seven.start,← d,t]; omega
  exact ⟨w,f,by rw [wave_iff,← f]; exact ⟨p,h⟩⟩

theorem bit_length (w : Word) :
    2^(w.length+1) ≤ Double.Seven.start (w++[O]) ∧
    Double.Seven.start (w++[O]) < 2^(w.length+2) := by
  have h := Double.Seven.sum w
  have p := Double.pos w
  rw [Double.Seven.start,mask_app,show mask [O]=1 by rfl,
    Nat.pow_succ _ (w.length+1),Nat.pow_succ]
  constructor <;> omega

theorem fixed_call (p : 0<n) (h : Double.Seven.B n=n) :
    ∃ w x, n=Double.Seven.start (w++[O]) ∧ wave (w++[O]) ∧ Full w (exit x) ∧
      Spins x ∧ 2^width x ≤ n ∧ n < 2^(width x+1) := by
  obtain ⟨w,rfl,g⟩ := canonical p h
  obtain ⟨x,d,r,e⟩ := fromWave g
  exact ⟨_,_,rfl,g,d,r,by rw [e]; exact bit_length _⟩

def letters : W → Nat
 | e => 0
 | o x | i x | t x => letters x + 1

theorem twice_letters (x) : 2*letters x ≤ width x := by
  induction x <;> simp only [letters,width] <;> omega

theorem marked (f : PCall x v) (d : v≠hit) : 2*letters x + 1 ≤ width x := by
  induction x generalizing v with
  | e => exact False.elim (d (f.unique .endWord))
  | o x ih =>
    obtain ⟨_,g,r,_⟩ := Short.nonzero f d
    have := ih g r
    rw [letters,width]; omega
  | i x ih =>
    obtain ⟨_,g,r,_⟩ := Short.nonone f d
    have := ih g r
    rw [letters,width]; omega
  | t x =>
    have := twice_letters x
    rw [letters,width]; omega

def Covers (k : Nat) := ∀ x, letters x ≤ k → Short.Around x → ∃ j, x = Short.known j

theorem covered (d : Covers k) (p : 0<n) (h : Double.Seven.B n=n)
    (b : n < 2^(2*k+4)) : ∃ j, n=root j := by
  obtain ⟨w,x,rfl,g,t,a,u,_⟩ := fixed_call p h
  have v : width x < 2*k+4 := by
    by_cases q : width x < 2*k+4
    · exact q
    · have r := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_gt q)
      exfalso; omega
  have f : Dependency.Path x 1 x := a.path
  cases x with
  | e | t _ =>
    rcases Dependency.path_split f with ⟨_,r⟩|⟨_,_,_,q,_⟩
    · contradiction
    · cases q
  | o y =>
    obtain ⟨z,r,s⟩ := (Dependency.viaZero _).mp f
    have m := marked s (by simp)
    have r₁ := call_score s (by simp)
    simp only [score,width] at r₁ v
    obtain ⟨j,rfl⟩ := d z (by omega) (.inr ⟨_,s,r⟩)
    cases s.unique (Block.child _ e j)
  | i x =>
    have c := (Dependency.one_iff x).mp f
    have := twice_letters x
    rw [width] at v
    obtain ⟨j,rfl⟩ := d x (by omega) c
    exact ⟨j,code_only g t⟩

end Decidability.M4N2.Gliders.Scan.T19.Power.Neg.Tri.Travel
