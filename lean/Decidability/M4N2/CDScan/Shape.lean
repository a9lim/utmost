import Decidability.M4N2.CDScan.Power

/-!
# Shape of consecutive frontier words

After the first restart there is a block of at least two ones,
delimited by a zero, with parity determined by the machine.
To restart again the initial run of zeros must be even.
-/

namespace Decidability.M4N2.CDScan

open Variant

variable {v : Variant} {x y : Word}

theorem shape {q} (p : Act v q x y) :
    ∃ k n t, y = zeros k (lead v :: ones (2*n+2) (O :: t)) := by
  induction p with
  | odd k x => exact ⟨0,k,x,rfl⟩
  | even _ ih =>
    obtain ⟨k,n,t,rfl⟩ := ih
    exact ⟨k+1,n,t,rfl⟩
  | one _ ih | pair _ _ _ ih => exact ih

theorem domainAux {q} (p : Act v q x y) :
    q = Op.wall → ∃ k t, x = zeros (2*k) (I :: t) := by
  induction p with
  | odd | even => intro e; cases e
  | one => exact fun _ => ⟨0,_,rfl⟩
  | pair _ _ ih _ =>
    obtain ⟨k,t,rfl⟩ := ih rfl
    exact fun _ => ⟨k+1,t,rfl⟩

theorem domain (p : R v x y) : ∃ k t, x = zeros (2*k) (I :: t) := domainAux p rfl

theorem zeros_unique {n m x y}
    (h : zeros n (I :: x) = zeros m (I :: y)) : n = m ∧ x = y := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => exact ⟨rfl,(List.cons.inj h).2⟩
    | succ => cases h
  | succ n ih =>
    cases m with
    | zero => cases h
    | succ =>
      obtain ⟨rfl,rfl⟩ := ih (List.cons.inj h).2
      exact ⟨rfl,rfl⟩

def frame (v : Variant) (k n : Nat) (t : Word) : Word :=
  match v with
  | turn => zeros (2*k+2) (ones (2*n+2) (O :: t))
  | _ => zeros (2*k) (ones (2*n+3) (O :: t))

theorem consecutive (hv : v ≠ plain) {z} (p : R v x y) (q : R v y z) :
    ∃ k n t, y = frame v k n t := by
  obtain ⟨i,n,t,rfl⟩ := shape p
  obtain ⟨k,u,e⟩ := domain q
  cases v with
  | plain => exact False.elim (hv rfl)
  | clear =>
    obtain ⟨rfl,_⟩ := zeros_unique e
    exact ⟨k,n,t,rfl⟩
  | turn =>
    have h : zeros i (O :: ones (2*n+2) (O :: t)) =
        zeros (i+1) (ones (2*n+2) (O :: t)) := by
      rw [show i+1 = 1+i by omega, zeros_add]
      rfl
    rw [show lead turn = O from rfl, h] at e ⊢
    obtain ⟨he,_⟩ := zeros_unique e
    cases k with
    | zero => exact False.elim (Nat.succ_ne_zero _ he)
    | succ k => exact ⟨k,n,t,by rw [he]; rfl⟩

def Jump (v : Variant) (g : Test) (y x : Word) := g x = false ∧ R v x y

def OnFrames (v g) := ∀ k n t, Acc (Jump v g) (frame v k n t)

theorem jump_iff (hv : v ≠ plain) (g) : Jump v g = Next v g := by
  funext y x
  exact propext (and_congr_right (fun _ => r_iff hv))

theorem frames_iff (hv : v ≠ plain) (g) : OnFrames v g ↔ Remaining v g := by
  unfold Remaining
  rw [← jump_iff hv]
  refine ⟨?_,fun h _ _ _ => h _⟩
  intro h x
  constructor
  intro y p
  constructor
  intro z q
  obtain ⟨k,n,t,rfl⟩ := consecutive hv p.2 q.2
  exact (h k n t).inv q

end Decidability.M4N2.CDScan
