import Decidability.M4N2.Gliders.M3.Clean

/-!
# Ten successive M3 returns on a clean normal word

The evaluator returns a derivation on success. A chain stops only
on the final D scan, from which the machine halts at the left edge.
-/

namespace Decidability.M4N2.Gliders.M3

open Tag

def check (n : Nat) (w : Word) : Option {e : Tag × Word // Eval w e.1 e.2} := by
  match n, w with
  | 0, _ | _, [] => exact none
  | k+1, i :: x =>
    if h : i = O then
      subst i
      match x with
      | [] => exact none
      | j :: x =>
        if p : j = O then
          subst j
          exact do
            let e ← check k x
            match e with
            | ⟨(d,y),g⟩ => return ⟨(b,J y),.pair g⟩
            | ⟨(b,y),g⟩ =>
              let ⟨(r,z),f⟩ ← check k y
              return ⟨(flip r,O :: z),.nested g f⟩
        else
          have := (bit j).resolve_left p
          subst j
          exact some ⟨(b,H x),.hit⟩
    else
      have := (bit i).resolve_left h
      subst i
      exact do
        let ⟨(q,y),g⟩ ← check k x
        return ⟨(flip q,O :: y),.one g⟩

inductive Chain : Nat → Word → Prop where
  | done {x y} : Eval x d y → Chain 0 x
  | more {x y n} : Next y x → Chain n y → Chain (n+1) x

def verify (n : Nat) (w : Word) : Option (PLift (Chain n w)) := by
  match n with
  | 0 => exact do
    let e ← check w.length w
    match e with
    | ⟨(b,_),_⟩ => none
    | ⟨(d,y),g⟩ => return ⟨.done g⟩
  | k+1 =>
    if p : glide w = false then
      exact do
        let e ← check w.length w
        match e with
        | ⟨(d,_),_⟩ => none
        | ⟨(b,y),g⟩ =>
          let ⟨r⟩ ← verify k y
          return ⟨.more ⟨p,g⟩ r⟩
    else exact none

def witness : Word :=
  [0,0,1,1,0,0,0,1,0,1,1,0,1,1,0,0,1,0,1,0,1,1,0,1,0,1,0,0,1,0,1,0,1,0,0,1,0,0,0,
   0,1,0,0,0,0,0,1,0,1,0,0,0,0,0,0,0,1,1,0,0,1,0,1,1,0,1,1,0,1,0,0,1,1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem ten : Normal witness ∧ bad witness = 0 ∧ Chain 10 witness :=
  ⟨.more .root, by decide +kernel, ((verify 10 witness).get (by decide +kernel)).down⟩

end Decidability.M4N2.Gliders.M3
