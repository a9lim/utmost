import Upstream.Parity.Execute

/-!
# Insertion at the front of the rack

A separate train between the gate and the endcap releases one spare at
a time. The fourth pass names the spare. The last release puts a new
endcap on the left of the waiting row and converts the old endcap
to the right endpoint of the new record.
-/

-- The compiler selects the queue locally. See Encoding.lean.
set_option linter.concreteInstances false

namespace Upstream.Parity.Board

variable [fmt : Mode]

open List UTMs
open UTMs.Binary13 (Cell Face Rule plain Plan Job)
open UTMs.Binary13.Plan (Role Pulse Storage values)

variable {σ α : Type} {P : Plan σ α} (D : Kit P)

def request (j : Job α) (t : σ) : Wires (Pulse σ α) := (some .boost,some (.make j t))

def enterGate (j : Job α) (t : σ) : Role α → Wires (Pulse σ α)
  | .endcap => request j t
  | _ => idle

def exitGate (j : Job α) (t : σ) : Role α → Wires (Pulse σ α)
  | .gate => request j t
  | _ => idle

def close : Job α → Role α → Role α
  | .seal x, .endcap => .right x
  | _, l => l

def new (j : Job α) (t : σ) : Tile σ α :=
  match j with
  | .add b => plain (temp b)
  | .seal _ => put t .endcap

variable {s t : σ} {j : Job α}

theorem generate (ho : P.order s = .make j t) (l : Role α) (i : Bool) :
    Four D true i i (enterGate j t l) (exitGate j t l) [put s l] [put t (close j l)] := by
  apply Four.control
  intro p u
  refine ⟨face (.charge j t) l,face (.release j t) l,face (.name j t) l,?_,?_,?_,?_⟩
  · simp only [face,rule,control,ho]
    cases l <;> rfl
  · cases l <;> rfl
  · cases l <;> rfl
  · cases l <;> cases j <;> rfl

theorem factory (j : Job α) (t : σ) :
    Four D true false true (request j t) (request j t)
      (train D.r) (train D.r ++ [new j t]) := by
  exact Four.boost _ (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (by cases j <;> intro p <;> rfl)

theorem retain (ho : P.order s = .make j t) (xs : Storage α) :
    Four D true true true idle idle (rack D.r s xs) (rack D.r t xs) := by
  induction xs with
  | nil => exact Four.nil
  | cons x xs ih =>
    have hl := generate D ho (.left x.1) true
    have hr := generate D ho (.right x.1) true
    have hb : Four D true true true idle idle (train D.r) (train D.r) :=
      (Four.same .blank (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)).many _
    have hp : Four D true true true idle idle (spares x.2) (spares x.2) :=
      (Four.same .pad (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)).many _
    have h := (((hl.append hb).append hp).append hr).append ih
    cases j <;> exact h

theorem add {b : Bool} (ho : P.order s = .make (.add b) t) (bs : List Bool) (xs : List α) :
    Runs D s bs xs t (b :: bs) xs := by
  apply Runs.of_four
  intro us hu
  refine ⟨us,true,hu,?_⟩
  have hg := generate D ho .gate false
  have hb := factory D (.add b) t
  have hw := waiting D bs true true (a := request (.add b) t)
    (fun _ _ => rfl) (fun _ _ => rfl)
  have he := generate D ho .endcap true
  have ht := generate D ho .tail true
  have h := ((((hg.append hb).append hw).append he).append (retain D ho us)).append ht
  simpa only [row,buffer,map_cons,append_assoc,cons_append,nil_append,close,new,
    enterGate,exitGate] using h

theorem seal_record {x : α} (ho : P.order s = .make (.seal x) t) (xs : List α) :
    Runs D s (true :: replicate D.r false) xs t [] (x :: xs) := by
  apply Runs.of_four
  intro us hu
  refine ⟨(x,0)::us,true,by simp [values] at hu ⊢; exact hu,?_⟩
  have hg := generate D ho .gate false
  have hb := factory D (.seal x) t
  let a := request (.seal x) t
  have hl : Four D true true true a a [plain (temp true)] [put t (.left x)] := by
    apply Four.one
    let b : Point σ α := temp true
    exact fun _ _ => ⟨plain b,plain b,plain b,.plain b,.plain b,.plain b,.plain b⟩
  have hw : Four D true true true a a [plain (temp false)] [plain .blank] := by
    apply Four.one
    let b : Point σ α := temp false
    exact fun _ _ => ⟨plain b,plain b,plain b,.plain b,.plain b,.plain b,.plain b⟩
  have he := generate D ho .endcap true
  have ht := generate D ho .tail true
  have h := ((((hg.append hb).append (hl.append (hw.many D.r))).append he).append
    (retain D ho us)).append ht
  simpa only [row,rack,flatMap_cons,buffer,map_cons,map_nil,map_replicate,record,spares,
    replicate_zero,train,append_assoc,cons_append,nil_append,close,new,enterGate,exitGate] using h

end Upstream.Parity.Board
