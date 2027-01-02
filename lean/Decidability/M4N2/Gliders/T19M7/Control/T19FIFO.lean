import Decidability.M4N2.Gliders.T19M7.Control.T19FIFOBlocks

/-!
# Queue and immediate execution on T19

A queued instruction updates one bit or requests a change of mode.
Each tick executes the oldest instruction. All other instructions
survive in order and the incoming one goes to the back of the queue.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.FIFO

open Utmost Control Formula Balance
open Row (header)

inductive State where
  /-- Queue entries are in execution order. There is always a front. -/
  | queued (bit : Bool) (front : Op) (rest : List Op)
  | immediate (v : Option Bool)
deriving DecidableEq

inductive Command where
  | add (o : Op)
  | tick (o : Op)
deriving DecidableEq

def enqueue (b : Bool) (q : List Op) (o : Op) : State :=
  match q with
  | [] => .queued b o []
  | a :: r => .queued b a (r ++ [o])

def advance (s : State) (c : Command) : State :=
  match s, c with
  | .queued b a r, .add o => .queued b a (r ++ [o])
  | .queued b a r, .tick o =>
    match applyOp a b with
    | some j => enqueue j r o
    | none => .immediate none
  | .immediate v, .tick o => .immediate (applyOp o (v.getD true))
  | .immediate none, .add _ => .immediate none
  | .immediate (some b), .add o => .queued b o []

def acceptState : State → Bool
  | .immediate _ => true
  | .queued .. => false

def runProgram (s : State) (cs : List Command) := cs.foldl advance s

def op : Command → Word
  | .add o => addOp o
  | .tick o => tickOp o
def script (cs : List Command) := cs.flatMap op

/-- Internally the newest record sits closest to the head. -/
def spaced : List Op → Word → Word
  | [], x => x
  | o :: os, x => stripe ++ (record o ++ spaced os x)

def content : List Op → Word → Word
  | [], x => x
  | o :: os, x => record o ++ spaced os x

theorem spaced_last (r : List Op) (a : Op) (x : Word) :
    spaced (r ++ [a]) x = stripe ++ content (r ++ [a]) x := by cases r <;> rfl

def encode : State → Word → Word
  | .immediate v, x => gate v ++ x
  | .queued b a r, x => header ++ content (r.reverse ++ [a]) (marker b ++ x)

def popped (r : List Op) : Option Bool → Word → Word
  | none, x => flag ++ x
  | some b, x => header ++ spaced r (marker b ++ x)

set_option maxRecDepth 18000
set_option maxHeartbeats 6000000

theorem pass (r : List Op) (a : Op) (b : Bool) (x : Word) :
    ∃ y, Acts passOp (header ++ content (r ++ [a]) (marker b ++ x))
      (popped r (applyOp a b) y) := by
  induction r with
  | nil =>
    obtain ⟨_,h⟩ := serve a b
    have d := h x
    simp only [List.append_assoc] at d
    rw [List.nil_append,content,spaced]
    cases e : applyOp a b with
    | none => rw [e] at d; exact ⟨_,d⟩
    | some j =>
      rw [e,changed,List.append_assoc] at d
      exact ⟨_,d⟩
  | cons o r ih =>
    obtain ⟨y,d⟩ := ih
    rw [List.cons_append,content,spaced_last]
    cases e : applyOp a b with
    | none =>
      rw [e,popped] at d
      obtain ⟨_,t⟩ := preserve o
      obtain ⟨_,u⟩ := copyFlag
      exact ⟨_,liftPass o d (t y) (u _)⟩
    | some j =>
      rw [e,popped] at d
      exact ⟨_,liftPass o d (store o _) (copyHead _)⟩

theorem putBack (b : Bool) (r : List Op) (o : Op) (x : Word) :
    encode (enqueue b r o) x =
      header ++ (record o ++ spaced r.reverse (marker b ++ x)) := by
  cases r with
  | nil => rfl
  | cons a r =>
    rw [enqueue,encode,List.reverse_append,List.reverse_singleton,List.reverse_cons]
    rfl

theorem tick (b : Bool) (a o : Op) (r : List Op) (x : Word) :
    ∃ y, Acts (tickOp o) (encode (.queued b a r) x)
      (encode (advance (.queued b a r) (.tick o)) y) := by
  obtain ⟨y,t⟩ := pass r.reverse a b x
  rw [advance]
  cases e : applyOp a b with
  | none =>
    rw [e,popped] at t
    obtain ⟨_,u⟩ := preserve o
    exact ⟨_,t.append (u y)⟩
  | some j =>
    rw [e,popped] at t
    refine ⟨y,?_⟩
    rw [putBack]
    exact t.append (store o _)

theorem add (b : Bool) (a o : Op) (r : List Op) (x : Word) :
    Acts (addOp o) (encode (.queued b a r) x) (encode (.queued b a (r ++ [o])) x) := by
  rw [encode,encode,List.reverse_append,List.reverse_singleton,List.singleton_append,
    List.cons_append,content,spaced_last]
  exact (copyHead _).append (store o _)

theorem one (s : State) (c : Command) (x : Word) :
    ∃ y, Acts (op c) (encode s x) (encode (advance s c) y) := by
  match s,c with
  | .queued b a r, .add o => exact ⟨_,add b a o r x⟩
  | .queued b a r, .tick o => exact tick b a o r x
  | .immediate v, .tick o =>
    obtain ⟨_,t⟩ := direct o v
    exact ⟨_,t x⟩
  | .immediate none, .add o =>
    obtain ⟨_,t⟩ := copyFlag.thenDo (preserve o)
    exact ⟨_,t x⟩
  | .immediate (some b), .add o =>
    obtain ⟨_,t⟩ := reset b
    have d := t x
    rw [List.append_assoc] at d
    exact ⟨_,d.append (store o _)⟩

theorem simulation (s : State) (cs : List Command) (x : Word) :
    ∃ y, Acts (script cs) (encode s x) (encode (runProgram s cs) y) := by
  induction cs generalizing s x with
  | nil => exact ⟨_,.nil _⟩
  | cons c cs ih =>
    obtain ⟨_,a⟩ := one s c x
    obtain ⟨_,t⟩ := ih (advance s c) _
    exact ⟨_,a.append t⟩

def label (s : State) := if acceptState s then 4 else 0
theorem output (s : State) (cs : List Command) (x : Word) :
    ∃ y, Acts (script cs ++ closeOp) (encode s x)
      (state (label (runProgram s cs)) ++ y) := by
  obtain ⟨y,a⟩ := simulation s cs x
  cases h : runProgram s cs with
  | immediate v =>
    rw [h] at a
    obtain ⟨_,u⟩ := endYes v
    exact ⟨_,a.append (u y)⟩
  | queued b o r =>
    rw [h] at a
    obtain ⟨_,u⟩ := endNo
    exact ⟨_,a.append (u _)⟩

def input (s : State) (cs : List Command) (x : Word) : Tape 2 :=
  Tape.atL (stream (script cs ++ closeOp) ++ [I,I,I]) (chunk 0 (encode s x))

theorem machine (s : State) (cs : List Command) (x : Word) :
    HaltsFrom (TM.ofCode 4 2 3854597411) 0 (input s cs x) ↔
      acceptState (runProgram s cs) = true := by
  rw [← show Live.M = TM.ofCode 4 2 3854597411 from Live.machine_eq.symm]
  obtain ⟨v,a⟩ := output s cs x
  apply (Formula.halts_iff (placement a [I,I,I])).trans
  rw [label]
  cases acceptState (runProgram s cs) with
  | true => exact ⟨fun _ => rfl,fun _ => accept v⟩
  | false => exact ⟨fun h => (reject v h).elim,by intro h; contradiction⟩

theorem reached (s : State) (cs : List Command) (x l : Word) :
    ∃ y, Reaches (TM.ofCode 4 2 3854597411)
      (A (chunk 0 (encode s x)) (stream (script cs) ++ l))
      (A (chunk 0 (encode (runProgram s cs) y)) l) := by
  rw [← show Live.M = TM.ofCode 4 2 3854597411 from Live.machine_eq.symm]
  obtain ⟨y,h⟩ := simulation s cs x
  exact ⟨y,placement h l⟩

def seedQueued : Word := [I,O,I,I,O,I,O,O,O,O,I,I,I,O,O]
def seedGate : Option Bool → Word
  | none => [I,O,O,I,O,O,O,I,O,I,O,O,O,I,O,I,O,O,O,I,O,O]
  | some false => [I,I,I,I,O,O,O,O,I,O,O,O,I,O]
  | some true => [I,O,O,I,O,O,O,O,O,I,O,O,O,O,O,I,O,O]
def seedWord : State → Word → Word
  | .queued b a r, x => seedQueued ++ content (r.reverse ++ [a]) (marker b ++ x)
  | .immediate v, x => seedGate v ++ x
def ending : Word := [O,O,I,I,O,I,I,I,I,I,O,O,I]
theorem ends : ending ++ cycle = closeOp := rfl

theorem init (s : State) (x : Word) : Acts cycle (seedWord s x) (encode s x) := by
  cases s with
  | queued b a r => exact run_ok (n := 120) (by decide +kernel) _
  | immediate v =>
    rw [seedWord,encode]
    apply run_ok (n := 120)
    rcases v with _|(_|_) <;> decide +kernel

def packed (s : State) (cs : List Command) (x : Word) :=
  I :: (Formula.wire (I :: (script cs ++ ending)) ++ [O,I]) ++ seedWord s x

theorem single (s : State) (cs : List Command) (x : Word) :
    ∃ y, J (packed s cs x) (some (state (label (runProgram s cs)) ++ y)) := by
  obtain ⟨y,a⟩ := output s cs x
  have t := (init s x).append a
  rw [← ends,← List.append_assoc (script cs),← List.append_assoc cycle] at t
  have g := Control.as_input (p := script cs ++ ending) t
  have e := pack_append (I :: (script cs ++ ending)) [] (seedWord s x)
  rw [List.append_nil] at e
  rw [e] at g
  refine ⟨y,?_⟩
  simp only [packed,List.cons_append,List.append_assoc,List.nil_append] at g ⊢
  exact g

theorem fifth (s : State) (cs : List Command) (x : Word) :
    ∃ y, J (packed s cs x) (some y) ∧
      y[4]? = some (if acceptState (runProgram s cs) then O else I) := by
  obtain ⟨_,h⟩ := single s cs x
  refine ⟨_,h,?_⟩
  rw [label]
  cases acceptState (runProgram s cs) <;> rfl

/-! ## Exact one-counter summary of the queue language -/

/-- The distance to the first switch, or the queue length and the bit
that would be left after all entries had run. -/
def forecast (b : Bool) : List Op → Nat × Option Bool
  | [] => (0,some b)
  | a :: q =>
    match applyOp a b with
    | none => (1,none)
    | some j => let (n,v) := forecast j q; (n+1,v)

def extend (t : Nat × Option Bool) (o : Op) : Nat × Option Bool :=
  match t with
  | (n,none) => (n,none)
  | (n,some b) => (n+1,applyOp o b)

theorem forecast_append (b : Bool) (q : List Op) (o : Op) :
    forecast b (q ++ [o]) = extend (forecast b q) o := by
  induction q generalizing b with
  | nil =>
    simp only [forecast,List.nil_append,extend]
    cases applyOp o b <;> rfl
  | cons a r ih =>
    rw [List.cons_append,forecast,forecast]
    cases applyOp a b with
    | none => rfl
    | some j =>
      simp only [ih]
      rcases forecast j r with ⟨_,_ | _⟩ <;> rfl

inductive Summary where
  | queued (t : Nat × Option Bool)
  | immediate (v : Option Bool)
deriving DecidableEq

def compress : State → Summary
  | .queued b a r => .queued (forecast b (a :: r))
  | .immediate v => .immediate v

def update (t : Summary) (c : Command) : Summary :=
  match t,c with
  | .queued h, .add o => .queued (extend h o)
  | .queued (n,none), .tick _ =>
    if n = 1 then .immediate none else .queued (n-1,none)
  | .queued (n,some b), .tick o => .queued (n,applyOp o b)
  | .immediate v, .tick o => .immediate (applyOp o (v.getD true))
  | .immediate none, .add _ => .immediate none
  | .immediate (some b), .add o => .queued (1,applyOp o b)

theorem compressed_add (b : Bool) (q : List Op) (o : Op) :
    compress (enqueue b q o) = .queued (extend (forecast b q) o) := by
  rw [← forecast_append]
  cases q <;> rfl

theorem forecast_none (b : Bool) (q : List Op) (n : Nat)
    (h : forecast b q = (n,none)) : n ≠ 0 := by
  cases q with
  | nil => simp [forecast] at h
  | cons a q =>
    rw [forecast] at h
    intro e
    subst n
    split at h
    · contradiction
    · rename_i j _
      cases t : forecast j q
      rw [t] at h
      simp at h

theorem next_summary (s : State) (c : Command) :
    compress (advance s c) = update (compress s) c := by
  match s,c with
  | .immediate _, .tick _ => rfl
  | .immediate none, .add _ => rfl
  | .immediate (some b), .add o =>
    change Summary.queued (forecast b [o]) = Summary.queued (1,applyOp o b)
    rw [forecast]
    cases applyOp o b <;> rfl
  | .queued b a r, .add o =>
    exact congrArg Summary.queued (forecast_append b (a::r) o)
  | .queued b a r, .tick o =>
    rw [advance,compress,forecast]
    cases applyOp a b with
    | none => rfl
    | some j =>
      change compress (enqueue j r o) = update (.queued ((forecast j r).1+1,(forecast j r).2)) (.tick o)
      rw [compressed_add]
      rcases h : forecast j r with ⟨n,_ | k⟩
      · have d := forecast_none j r n h
        cases n with
        | zero => exact (d rfl).elim
        | succ n => rfl
      · rfl

theorem one_counter (s : State) (cs : List Command) :
    compress (runProgram s cs) = cs.foldl update (compress s) := by
  induction cs generalizing s with
  | nil => rfl
  | cons c cs ih =>
    change compress (runProgram (advance s c) cs) = _
    rw [ih,next_summary]
    rfl

def check (s : State) (cs : List Command) : Bool :=
  match cs.foldl update (compress s) with
  | .immediate _ => true
  | .queued _ => false

theorem check_ok (s : State) (cs : List Command) (x : Word) :
    check s cs = true ↔ HaltsFrom (TM.ofCode 4 2 3854597411) 0 (input s cs x) := by
  rw [machine,check,← one_counter]
  cases runProgram s cs <;> rfl

end Decidability.M4N2.Gliders.Scan.T19.Power.FIFO
