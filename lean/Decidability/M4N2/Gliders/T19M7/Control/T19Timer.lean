import Decidability.M4N2.Gliders.T19M7.Control.T19FIFO

/-!
# Every finite transition table in the T19 queue model

A switch scheduled in 2i+1 ticks represents state i. A round reduces
all positive indices by one. At zero it loads any new index.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Timer

open Utmost FIFO

def ident : Op := (some false, some true)
def force : Op := (none, none)
def clock : Command := .tick ident
def wait : Command := .add ident
def arm : Command := .add force

def timer (i : Nat) : Summary := .queued (2*i+1,none)
def play (cs : List Command) (s : Summary) := cs.foldl update s
theorem seq (cs ds : List Command) (s : Summary) :
    play (cs ++ ds) s = play ds (play cs s) := List.foldl_append

def padding (n : Nat) := List.replicate n wait
def stage (m j : Nat) :=
  [clock,clock] ++ padding (2*j) ++ [arm] ++ padding (2*(m-j))

theorem quiet (n i : Nat) : play (padding n) (timer i) = timer i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [padding,List.replicate_succ]
    exact ih

theorem padLast (n : Nat) : padding (n+1) = padding n ++ [wait] := by
  unfold padding
  induction n with
  | zero => rfl
  | succ n ih =>
    conv => lhs; rw [List.replicate_succ,ih]
    rw [List.replicate_succ,List.cons_append]

theorem count (n : Nat) :
    play (padding (n+1)) (.immediate (some true)) = .queued (n+1,some true) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e : padding (n+1+1) = padding (n+1) ++ [wait] := by
      exact padLast _
    rw [e,seq,ih]
    rfl

theorem launch (j : Nat) :
    play (padding (2*j) ++ [arm]) (.immediate (some true)) = timer j := by
  rw [seq]
  unfold timer
  cases 2*j with
  | zero => rfl
  | succ n => rw [count]; rfl

theorem restart (m j : Nat) : play (stage m j) (timer 0) = timer j := by
  rw [stage,seq,List.append_assoc,seq]
  change play _ (play _ (.immediate (some true))) = _
  rw [launch,quiet]

theorem tick (i : Nat) : play [clock,clock] (timer (i+1)) = timer i := by
  rw [timer,Nat.mul_succ]
  rfl

theorem decrease (m j i : Nat) : play (stage m j) (timer (i+1)) = timer i := by
  rw [stage,seq,seq,seq,tick,quiet]
  exact quiet _ _

def tableCode (m : Nat) : Nat → (Nat → Nat) → List Command
  | 0, _ => []
  | k+1, f => stage m (f 0+k) ++ tableCode m k (fun i => f (i+1))

theorem skip (m k j : Nat) (f : Nat → Nat) :
    play (tableCode m k f) (timer (j+k)) = timer j := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    rw [tableCode,seq,← Nat.add_assoc,decrease]
    exact ih _

/-- The state bound applies only to the argument. Images can be any
natural numbers, even outside the range of the original table. -/
theorem arbitrary (m k i : Nat) (f : Nat → Nat) (h : i < k) :
    play (tableCode m k f) (timer i) = timer (f i) := by
  induction k generalizing f i with
  | zero => omega
  | succ k ih =>
    rw [tableCode,seq]
    cases i with
    | zero => rw [restart,skip]
    | succ i =>
      rw [decrease]
      exact ih i _ (by omega)

variable {k : Nat} {α : Type}

def widen (g : Fin k → Nat) (i : Nat) := if h : i < k then g ⟨i,h⟩ else 0
def emit (g : Fin k → Nat) := tableCode (2*k) k (widen g)

theorem table (g : Fin k → Nat) (i : Fin k) :
    play (emit g) (timer i.val) = timer (g i) := by
  rw [emit,arbitrary _ _ _ _ i.isLt,widen,dif_pos i.isLt]

def letter (delta : α → Fin k → Fin k) (a : α) := emit (fun i => (delta a i).val)

def step (delta : α → Fin k → Fin k) (q : Fin k) (a : α) := delta a q
def automaton (delta : α → Fin k → Fin k) (q : Fin k) (xs : List α) := xs.foldl (step delta) q

theorem process (delta : α → Fin k → Fin k) (q : Fin k) (xs : List α) :
    play (xs.flatMap (letter delta)) (timer q.val) = timer (automaton delta q xs).val := by
  induction xs generalizing q with
  | nil => rfl
  | cons a xs ih =>
    rw [List.flatMap_cons,seq,letter,table]
    exact ih _

def startState : State := .immediate (some false)
def setup (q : Fin k) := [arm] ++ emit (fun _ : Fin k => q.val)
def ending (accept : Fin k → Bool) := emit (fun i => if accept i then 0 else 1) ++ [clock]
def program (delta : α → Fin k → Fin k) (q : Fin k)
    (accept : Fin k → Bool) (xs : List α) :=
  setup q ++ (xs.flatMap (letter delta) ++ ending accept)

theorem starts (q : Fin k) : play (setup q) (compress startState) = timer q.val := by
  have t : play [arm] (compress startState) = timer 0 := rfl
  rw [setup,seq,t]
  exact table (fun _ : Fin k => q.val) ⟨0,Nat.lt_of_le_of_lt (Nat.zero_le q.val) q.isLt⟩

def finalMode (s : Summary) := match s with
  | .immediate _ => true
  | .queued _ => false

theorem ends (accept : Fin k → Bool) (q : Fin k) :
    finalMode (play (ending accept) (timer q.val)) = accept q := by
  rw [ending,seq,table]
  cases accept q <;> rfl

theorem summary (delta : α → Fin k → Fin k) (q : Fin k)
    (accept : Fin k → Bool) (xs : List α) :
    acceptState (runProgram startState (program delta q accept xs)) =
      accept (automaton delta q xs) := by
  have e : ∀ s, acceptState s = finalMode (compress s) := by
    intro s
    cases s <;> rfl
  rw [e,one_counter]
  change finalMode (play _ _) = _
  rw [program,seq,starts,seq,process,ends]

def input (delta : α → Fin k → Fin k) (q : Fin k)
    (accept : Fin k → Bool) (xs : List α) (x : Word) :=
  FIFO.input startState (program delta q accept xs) x

theorem machine (delta : α → Fin k → Fin k) (q : Fin k)
    (accept : Fin k → Bool) (xs : List α) (x : Word) :
    HaltsFrom (TM.ofCode 4 2 3854597411) 0 (input delta q accept xs x) ↔
      accept (automaton delta q xs) = true := by
  rw [input,FIFO.machine,summary]

theorem single (delta : α → Fin k → Fin k) (q : Fin k)
    (accept : Fin k → Bool) (xs : List α) (x : Word) :
    ∃ y, J (FIFO.packed startState (program delta q accept xs) x) (some y) ∧
      y[4]? = some (if accept (automaton delta q xs) then O else I) := by
  rw [← summary delta q accept xs]
  exact FIFO.fifth _ _ _

def width (cs : List Command) := (Formula.stream (script cs)).length
theorem width_add (cs ds : List Command) : width (cs ++ ds) = width cs + width ds := by
  simp only [width,script,List.flatMap_append,Formula.stream_append,List.length_append]

theorem width_pad (n : Nat) : width (padding n) = 74*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [padLast,width_add,ih,Nat.mul_succ]
    rfl

theorem width_stage (m j : Nat) (h : j ≤ m) : width (stage m j) = 274 + 148*m := by
  simp only [stage,width_add,width_pad,
    show width [clock,clock] = 116 by rfl,show width [arm] = 158 by rfl]
  omega

theorem width_table (m n : Nat) (f : Nat → Nat)
    (h : ∀ i, i < n → f i + (n-1-i) ≤ m) :
    width (tableCode m n f) = (274+148*m)*n := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    have e := h 0 (Nat.zero_lt_succ n)
    rw [tableCode,width_add,width_stage m _ (by omega),ih,Nat.mul_succ,Nat.add_comm]
    intro i hi
    have := h (i+1) (by omega)
    omega

def blockWidth (k : Nat) := (274+296*k)*k

theorem width_emit (g : Fin k → Nat) (h : ∀ i, g i ≤ k) :
    width (emit g) = blockWidth k := by
  rw [emit,width_table]
  · rw [blockWidth,show 274+148*(2*k) = 274+296*k by omega]
  intro i hi
  rw [widen,dif_pos hi]
  have := h ⟨i,hi⟩
  omega

theorem width_symbol (delta : α → Fin k → Fin k) (a : α) :
    width (letter delta a) = blockWidth k :=
  width_emit _ (fun i => Nat.le_of_lt (delta a i).isLt)

theorem width_program (delta : α → Fin k → Fin k) (q : Fin k)
    (accept : Fin k → Bool) (xs : List α) :
    width (program delta q accept xs) = 216 + blockWidth k * (xs.length + 2) := by
  have core : width (xs.flatMap (letter delta)) = blockWidth k * xs.length := by
    induction xs with
    | nil => rfl
    | cons a r ih =>
      rw [List.flatMap_cons,width_add,width_symbol,ih,List.length_cons,Nat.mul_succ,Nat.add_comm]
  have g : ∀ i, (if accept i then 0 else 1) ≤ k := by
    intro i
    have := q.isLt
    split <;> omega
  rw [program,setup,ending,width_add,width_add,width_add,width_add,
    width_emit _ (fun _ => Nat.le_of_lt q.isLt),core,width_emit _ g,
    show width [arm] = 158 by rfl,show width [clock] = 58 by rfl,Nat.mul_add]
  omega

end Decidability.M4N2.Gliders.Scan.T19.Power.Timer
