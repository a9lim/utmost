import Decidability.M4N2.Gliders.T19M7.Trits.T19Ternary

/-!
# Changing the endpoint in the ternary evaluator

T19 uses jump e. M7 uses jump (i e). Both use precisely EvalT.
Labels nextW and exit have the same syntactic roles, while only T19
automatically iterates a nextW answer with no further input.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Tiles.Golden.TriPos

open Utmost Neg Neg.Tri Neg.Tri.W Neg.Tri.Result

abbrev push := jump (i e)
abbrev PCall := EvalT push

def exchange : W → W
 | e => e
 | o x => i (exchange x)
 | i x => o (exchange x)
 | t x => t (exchange x)

def val (x : W) := value (exchange x)
def arg (x : W) := Rays.core (val x)
def outN : Tri.Result → Nat
 | hit => 0
 | nextW x => B (val x)
 | exit x => arg x

variable {x y u w : W} {v z : Tri.Result} {n k m b a r : Nat}

theorem invol (w : W) : exchange (exchange w) = w := by
  induction w <;> simp_all only [exchange]

theorem val_o (x : W) : val (o x) = B (val x) := rfl
theorem val_i (x : W) : val (i x) = Rays.lo (val x) := rfl
theorem val_t (x : W) : val (t x) = Rays.lock (val x) := rfl

theorem val_push (x : W) : val (push x) = A (val x) := by
  induction x with
  | e =>
    change Rays.lo 0 = A 0
    rw [Rays.lo,B,A0]
  | o x ih =>
    change Rays.lo (val (push x)) = A (B (val x))
    rw [ih,Rays.lo,B_A,Nat.add_sub_cancel]
  | i x => exact (Rays.AL _).symm
  | t x =>
    change Rays.lo (B (val x)) = A (Rays.lock (val x))
    rw [← Rays.AQ,Rays.lock]

theorem swap_num (v : Tri.Result) : outN (Tri.turn v) = liftZ (outN v) := by
  cases v with
  | hit => rfl
  | nextW x =>
    change A (B (val x)) = liftZ (B (val x))
    rw [liftZ_pos (Nat.lt_trans (by decide) (ltB _)),ZB]
  | exit x =>
    change B (B (val x)) = liftZ (A (B (val x)))
    rw [liftZ_pos (posA _),ZA]

theorem pushD (x : W) : liftZ (B (val x)+1) = outN (nextW (push x)) := by
  rw [liftZ_pos (Nat.zero_lt_succ _),Zs,← B_A,outN,val_push]

theorem pushI (x : W) : liftZ (B (B (val x))+1) = outN (nextW (i (push x))) := by
  rw [liftZ_pos (Nat.zero_lt_succ _),Zs,← B_A,outN,val_i,val_push,Rays.lo,B_A (val x),
    Nat.add_sub_cancel]

theorem nested_arg (x : W) (f : F (A (val x)) a) (g : F a b)
    (h : F (liftZ b) r) : F (arg x) (liftZ r) :=
  .nest (Rays.coreHi (val x) |> Nat.lt_trans (by decide)) (nestAB _)
    (by change F (2*A (B (val x))-Z (A (B (val x)))) a; rw [downAB]; exact f) g h

theorem invert_arg (h : F (arg x) k) :
    ∃ a b r, F (A (val x)) a ∧ F a b ∧ F (liftZ b) r ∧ k = liftZ r := by
  have p := Rays.coreHi (val x)
  have g : Nested (arg x) := nestAB _
  generalize e : arg x = n at h
  change 2 < arg x at p
  cases h with
  | zero | stop => exfalso; omega
  | simple _ t => exact (t (e ▸ g)).elim
  | nest _ _ s t u =>
    rw [← e] at s
    unfold arg Rays.core at s
    rw [downAB] at s
    exact ⟨_,_,_,s,t,u,rfl⟩

theorem firstI (x : W) : F (A (val (i x))) (arg x) := by
  have z : A (val (i x))+1 = arg x := by rw [val_i,Rays.AL,Rays.lock,Rays.oneq]; rfl
  rw [← z,val_i,← Rays.AQ]
  exact F.simple (Nat.lt_trans (by decide : 1 < 2) (Rays.flatHi _)) (simpleAA _)

theorem firstT (x : W) : F (A (val (t x))) (B (B (val x))) := by
  have e : A (val (t x))+1 = B (B (val x)) := by
    rw [val_t,Rays.lock,Rays.AQ,Rays.onelo]
  rw [← e,val_t,← Rays.AL]
  exact F.simple (Nat.lt_trans (by decide : 1 < 2) (Rays.flatHi _)) (simpleAA _)

theorem lastT (x : W) : F (arg (t x)) (outN (nextW (t (push x)))) := by
  have g : liftZ (B (B (val x))+1) = B (A (B (val x))) := by
    rw [liftZ_pos (Nat.zero_lt_succ _),Zs,← B_A]
  have h : liftZ (B (A (B (val x)))+1) = outN (nextW (t (push x))) := by
    rw [liftZ_pos (Nat.zero_lt_succ _),Zs,← B_A,outN,val_t,val_push,← Rays.AL,
      Rays.lo,B_A (val x),Nat.add_sub_cancel]
  rw [← h]
  exact nested_arg _ (firstT _) (F.simpleB' _) (by rw [g]; exact F.simpleB' _)

theorem invertI (h : F (arg (i x)) k) :
    ∃ b r, F (arg x) b ∧ F (liftZ b) r ∧ k = liftZ r := by
  obtain ⟨_,_,_,p,g,t,rfl⟩ := invert_arg h
  cases (firstI x).unique p
  exact ⟨_,_,g,t,rfl⟩

theorem to_num (p : PCall x v) : F (arg x) (outN v) := by
  induction p with
  | endWord =>
    exact nested_arg e (a := 0) (b := 0) (r := 0)
      (by change F (A 0) 0; rw [A0]; exact .stop) .zero .zero
  | marker x => exact lastT x
  | zeroEnd _ ih => exact nested_arg _ (r := 0) (b := 0) ih .zero .zero
  | @zeroMore x u _ ih =>
    rw [← pushD (push u)]
    exact nested_arg _ ih (F.simpleB' _) (by rw [pushD]; exact F.simpleB' _)
  | zeroExit _ _ ih ih' =>
    obtain ⟨_,_,g,h,e⟩ := invertI ih'
    rw [e]; exact nested_arg _ ih g h
  | oneEnd _ ih => exact nested_arg _ (r := 0) (firstI _) ih .zero
  | oneMore _ _ ih ih' =>
    rw [swap_num]
    exact nested_arg _ (firstI _) ih (by rw [← swap_num]; exact ih')
  | @oneExit x u _ ih =>
    rw [← pushI]
    exact nested_arg _ (firstI _) ih (by rw [← swap_num]; exact F.simpleB' _)

def Spec (n k : Nat) := ∀ w, n = arg w → ∃ z, PCall w z ∧ outN z = k

theorem rebuildI (g : F (liftZ b) r) (ih : Spec (arg x) b) (ir : Spec (liftZ b) r) :
    ∃ z, PCall (i x) z ∧ outN z = liftZ r := by
  obtain ⟨v,p,rfl⟩ := ih _ rfl
  cases v with
  | hit => rw [g.unique .zero]; exact ⟨_,.oneEnd p,rfl⟩
  | nextW u =>
    obtain ⟨z,h,rfl⟩ := ir u (swap_num (nextW u)).symm
    exact ⟨_,.oneMore p h,swap_num z⟩
  | exit u =>
    rw [← swap_num] at g
    rw [g.unique (F.simpleB' (B (val u)))]
    exact ⟨_,.oneExit p,(pushI u).symm⟩

theorem rebuildO (q : F a b) (g : F (liftZ b) r)
    (ih : Spec (arg x) a) (ib : Spec a b) (ir : Spec (liftZ b) r) :
    ∃ z, PCall (o x) z ∧ outN z = liftZ r := by
  obtain ⟨v,p,rfl⟩ := ih _ rfl
  cases v with
  | hit =>
    cases q.unique .zero
    rw [g.unique .zero]
    exact ⟨_,.zeroEnd p,rfl⟩
  | nextW u =>
    have e := q.unique (F.simpleB' (val u))
    subst b
    rw [pushD] at g
    rw [g.unique (F.simpleB' (val (push u)))]
    exact ⟨_,.zeroMore p,(pushD _).symm⟩
  | exit u =>
    obtain ⟨z,h,e⟩ := rebuildI (x := u) g ib ir
    exact ⟨_,.zeroExit p h,e⟩

theorem recover_num (h : F n k) : Spec n k := by
  induction h with
  | zero =>
    intro x h
    have e : 2 < arg x := Rays.coreHi _
    exfalso; omega
  | stop =>
    intro x h
    have e : 2 < arg x := Rays.coreHi _
    exfalso; omega
  | simple _ p =>
    intro x e
    exact (p (e.symm ▸ (show Nested (arg x) from nestAB _))).elim
  | @nest n a b r p t u g h ia ib ir =>
    intro x e
    subst n
    have s : 2*arg x-Z (arg x) = A (val x) := downAB _
    rw [s] at u ia
    cases x with
    | e =>
      have q := (to_num (.endWord : PCall _ _)).unique (F.nest p t (s.symm ▸ u) g h)
      exact ⟨_,.endWord,q⟩
    | t x =>
      have q := (lastT x).unique (F.nest p t (s.symm ▸ u) g h)
      exact ⟨_,.marker x,q⟩
    | i x =>
      have d := u.unique (firstI x)
      subst a
      exact rebuildI h ib ir
    | o x => exact rebuildO g h ia ib ir

theorem call_iff {k : Nat} : F (arg x) k ↔ ∃ z, PCall x z ∧ outN z = k := by
  constructor
  · intro h; exact recover_num h _ rfl
  · rintro ⟨_,p,rfl⟩; exact to_num p

theorem no_answer (p : ¬∃ z, PCall x z) : ¬∃ k, F (arg x) k := by
  rintro ⟨_,g⟩
  obtain ⟨_,h,_⟩ := call_iff.mp g
  exact p ⟨_,h⟩

end Decidability.M4N2.Gliders.Scan.T19.Power.Tiles.Golden.TriPos
