import Upstream.Parity.Timer
import UTMs.Binary13.Complete

/-!
# From scans to binary Turing machines

Two parity scans give a scan modulo four, by the upstream carry lemma.
Use it to run the two stacks of `UTMs.Binary14.Solo`. A stack search
retains every fourth candidate until a single selection remains.
The last scan writes a new record and broadcasts the new head bit.
-/

-- The compiler selects the queue locally. See Encoding.lean.
set_option linter.concreteInstances false

namespace Upstream.Parity.Stacks

variable [fmt : Mode]

open List UTMs
open UTMs.Binary13 (Controller)
open UTMs.Binary13.Modulo (convert low high zero)
open UTMs.Binary14 UTMs.Binary14.Solo UTMs.Binary14.Parity

abbrev Device {σ α : Type} (C : Solo.Controller σ α) := Board.Kit (convert C).plan

section
variable {σ α : Type} {C : Solo.Controller σ α} (D : Device C)

def Sends (s : σ) (xs : List α) (t : σ) (ys : List α) :=
  Timer.Step D (s,none) (xs.map zero) (t,none) (ys.map zero)

theorem move {s t : σ} {xs ys : List α} (hs : C.stop s = none)
    (h : C.step s xs = (t,ys)) : Sends D s xs t ys := by
  have lo := Timer.step D (s := (s,none)) (by simp [convert,hs]) (low C s xs)
  have hi := high C s xs
  rw [h] at hi
  exact Board.Runs.trans lo (Timer.step D rfl hi)

theorem Sends.then_do {D : Device C} {s t u : σ} {xs ys zs : List α}
    (h : Sends D s xs t ys) (g : Sends D t ys u zs) : Sends D s xs u zs :=
  Board.Runs.trans h g

end

variable {Q : Type} {M : Binary.Machine Q}

abbrev Kit (M : Binary.Machine Q) := Device (Solo.machine M)

variable (D : Kit M) {q : Q} {b : Bool} {a : Binary.Action Q}
    {xs : List Item} {k : ℕ} {w : List Poly.Value}

theorem search (ha : M.table q b = some a)
    (r : Solo.Ready a.move w (base w.length) k xs) (hw : 0 < w.length) :
    ∃ ys, Selected a.move w ys ∧ Sends D ⟨q,b,.pick⟩ xs ⟨q,b,.pop⟩ ys := by
  induction k generalizing xs
  all_goals
    have h₀ : Sends D ⟨q,b,.pick⟩ xs ⟨q,b,.check⟩ (Solo.choose xs) :=
      move D (by simp [Solo.machine,Solo.stop,ha]) rfl
    have h₁ : Sends D ⟨q,b,.check⟩ (Solo.choose xs)
        ⟨q,b,if marks Item.clock (Solo.choose xs) % 4 = 1 then .promote else .count⟩
        (inspectRow xs) := move D rfl rfl
    rw [choose_clock,r.clock] at h₁
    have g := h₀.then_do h₁
    clear h₁
  case zero =>
    have h₂ : Sends D ⟨q,b,.promote⟩ (inspectRow xs) ⟨q,b,.pop⟩
        ((inspectRow xs).map (Item.promote (decide (marks Item.extra (inspectRow xs)%4 = 3)))) := by
      apply move D rfl
      change (Control.mk q b .pop, sweep Item.extra (fun x _ =>
        Item.promote (decide (marks Item.extra (inspectRow xs)%4 = 3)) x) (inspectRow xs)) = _
      rw [constant]
    rw [r.promote] at h₂
    exact ⟨_,Solo.promote r hw,g.then_do h₂⟩
  case succ k ih =>
    obtain ⟨ys,hy,h₃⟩ := ih r.advance
    rw [ite_eq_right (by rw [Nat.pow_succ]; omega : 4^(k+1)%4 ≠ 1)] at g
    have h₂ : Sends D ⟨q,b,.count⟩ (inspectRow xs) ⟨q,b,.pick⟩ (reduceRow xs) := move D rfl rfl
    exact ⟨ys,hy,g.then_do (h₂.then_do h₃)⟩

theorem commit (ha : M.table q b = some a) (x : Bool) (hx : marks Item.bit xs = x.toNat) :
    Sends D ⟨q,b,.pop⟩ xs ⟨a.next,x,.pick⟩ ((Solo.store a xs).map (init (Poly.direction M a.next x))) := by
  apply move D rfl
  have hb : decide (x.toNat%4%2 = 1) = x := by cases x <;> rfl
  simp only [Solo.Controller.step,Solo.machine,signal,edit,Solo.insert,dest,next,ha,hx,hb,
    Option.map_some,Option.getD_some,↓reduceIte,constant,Solo.store,map_cons,map_map,Function.comp_def]
  rfl

theorem step {c : Binary.Config Q} {us : Memory} (hu : Stores c us)
    (ha : M.fetch c = some a) :
    let d := Binary.execute c.tape a
    ∃ vs, Stores d vs ∧ Sends D (control c) (Binary13.Stack.records M c us) (control d) (Binary13.Stack.records M d vs) := by
  change M.table c.state c.tape.read = some a at ha
  have hl : (values us).length = us.length := length_map _
  have g : Solo.Ready a.move (values us) (base (values us).length)
      (depth us.length) (us.map (init a.move)) := by
    rw [hl]
    exact Solo.ready _ _ _ hu.base (base_upper _)
  obtain ⟨ys,hy,h⟩ := search D ha g (by rw [hl]; exact hu.pos)
  obtain ⟨hv,_,hr⟩ := update_stores hu hy
  have hc := commit D ha _ hy.bit
  rw [← hr] at hc
  refine ⟨_,hv,?_⟩
  rw [Binary13.Stack.records,Poly.direction,ha]
  exact h.then_do hc

end Upstream.Parity.Stacks
