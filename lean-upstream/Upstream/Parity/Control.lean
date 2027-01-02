import Upstream.Parity.Four
import UTMs.Binary13.Records

/-!
# Four passes for each instruction of a finite plan

Use the order, signal and edit interface of the upstream stack proof.
A scan takes two phase readings, requests growth where needed, then
compares the new readings with the old ones. An insertion uses the
same four passes to charge, grow and label one new packet.
-/

-- The compiler selects the queue locally. See Encoding.lean.
set_option linter.concreteInstances false

namespace Upstream.Parity

variable [fmt : Mode]

open List UTMs
open UTMs.Binary13 (Cell Face Rule plain Plan Job)
open UTMs.Binary13.Plan (Role Pulse)

theorem Four.control {A E : Type} {f : Rule A E} {D : Hardware f}
    {t i : Bool} {a b : Wires E} {x : Face A} {y : Cell A E}
    (h : ∀ p u, ∃ l m n : Face A, f x p none = .normal l a.1 b.1 ∧
      f l (p ^^ u) a.1 = plain m ∧ f m (p ^^ i) none = .normal n a.2 b.2 ∧
      f n (p ^^ i ^^ u ^^ t) a.2 = y) : Four D t i i a b [plain x] [y] := by
  apply one
  intro p u
  obtain ⟨l,m,n,h₀,h₁,h₂,h₃⟩ := h p u
  refine ⟨.normal l a.1 b.1,plain m,.normal n a.2 b.2,?_,?_,?_,?_⟩
  · rw [← h₀]; exact .plain _
  · rw [← h₁]; exact .link _
  · rw [← h₂]; exact .plain _
  · rw [← h₃]; exact .link _

namespace Board

inductive Stage (σ α : Type)
  | ready (s : σ)
  | arm (s : σ) (p : Bool)
  | sense (s : σ) (p u : Bool)
  | edit (s : σ) (prior phase old : Bool)
  | charge (j : Job α) (s : σ)
  | release (j : Job α) (s : σ)
  | name (j : Job α) (s : σ)
  | stop
  deriving Fintype

inductive Label (σ α : Type)
  | endpt (stage : Stage σ α) (role : Role α)
  | waiting (left : Bool)
  deriving Fintype

abbrev Tile (σ α : Type) := Cell (Label σ α) (Pulse σ α)
abbrev Line (σ α : Type) := List (Tile σ α)
abbrev Message (σ α : Type) := Option (Pulse σ α)
abbrev Point (σ α : Type) := Face (Label σ α)

variable {σ α : Type}

def face (p : Stage σ α) (l : Role α) : Point σ α := .letter (.endpt p l)
def put (s : σ) (l : Role α) : Tile σ α := plain (face (.ready s) l)
def temp (a : Bool) : Point σ α := .letter (.waiting a)

def gate (p : Stage σ α) (e : Message σ α) (l : Role α) : Tile σ α :=
  match l with
  | .gate => .normal (face p l) none e
  | .endcap => .normal (face p l) e none
  | _ => plain (face p l)

def pulse (b : Bool) : Message σ α := if b then some .boost else none

variable (P : Plan σ α)

def arm (s : σ) (p : Bool) (l : Role α) : Tile σ α :=
  let a := face (.arm s p) l
  match l with
  | .left x => .normal a none (pulse (P.signal s x))
  | .right x => .normal a (pulse (P.signal s x)) none
  | _ => plain a

def finish (l : Role α) : Tile σ α :=
  let a := face .stop l
  match l with
  | .gate => .normal a none (some .stop)
  | .tail => .normal a (some .stop) none
  | _ => plain a

def revised (s : σ) (i t : Bool) : Role α → Role α
  | .left x => .left (P.edit s x i t)
  | .right x => .right (P.edit s x i t)
  | l => l

def control (l : Role α) (b : Bool) : Stage σ α → Tile σ α
  | .ready s =>
    match P.order s with
    | .scan => arm P s b l
    | .make j s' => gate (.charge j s') (some .boost) l
    | .halt => finish l
  | .arm s p => plain (face (.sense s p (p ^^ b)) l)
  | .sense s p u => plain (face (.edit s (P.prior s l (p ^^ b)) b u) l)
  | .edit s i q u =>
    let t := q ^^ b ^^ u
    put (P.next s t) (revised P s i t l)
  | .charge j s => plain (face (.release j s) l)
  | .release j s => gate (.name j s) (some (.make j s)) l
  | .name j s =>
    match l,j with
    | .endcap,.seal x => put s (.right x)
    | _,_ => put s l
  | .stop => .drain

def rule : Rule (Label σ α) (Pulse σ α)
  | .letter (.endpt stage l), b, _ => control P l b stage
  | _, _, some .stop => .drain
  | .blank, _, some .boost => .grow
  | .pad, _, some (.make (.add a) _) => plain (temp a)
  | .pad, _, some (.make (.seal _) s) => put s .endcap
  | .letter (.waiting a), _, some (.make (.seal x) s) =>
    if a then put s (.left x) else plain .blank
  | x, _, _ => plain x

abbrev Kit := Hardware (rule P)

end Board

end Upstream.Parity
