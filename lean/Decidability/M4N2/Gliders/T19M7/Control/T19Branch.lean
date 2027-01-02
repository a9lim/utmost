import Decidability.M4N2.Gliders.T19M7.Control.T19Timer

/-!
# Branching on a bit, at any width

Each level reads one input bit. Its two successor functions on k states
may be arbitrary. The input controls the same fixed selector at every
level, independently of k and of the two functions.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Branch

open Utmost FIFO Timer

variable {k : Nat} {α : Type}

def pick : Bool → List Command
  | false => [wait,.add (some true,some true)]
  | true => [clock,.tick (some false,some false)]

def index (i : Nat) (b : Bool) := if b then 2*i else 2*i+1

theorem selects (i : Nat) (b : Bool) :
    play (pick b) (timer (2*i+1)) = timer (index i b) := by
  cases b
  · rfl
  · rw [timer, Nat.mul_succ]
    rfl

structure Level (α : Type) (k : Nat) where
  var : α
  next : Bool → Fin k → Fin k

def splitCode (k : Nat) := Timer.emit (fun i : Fin k => 2*i.val+1)
def mergeIndex (l : Level α k) (j : Fin (2*k)) : Nat :=
  (l.next (decide (j.val%2 = 0)) ⟨j.val/2, by omega⟩).val

def branch (l : Level α k) (b : Bool) :=
  splitCode k ++ (pick b ++ Timer.emit (mergeIndex l))

def chosen (i : Fin k) (b : Bool) : Fin (2*k) :=
  ⟨index i.val b, by unfold index; split <;> omega⟩
theorem merge (l : Level α k) (i : Fin k) (b : Bool) :
    mergeIndex l (chosen i b) = (l.next b i).val := by
  unfold mergeIndex
  have a : (chosen i b).val/2 = i.val := by cases b <;> simp [chosen,index] <;> omega
  have e : decide ((chosen i b).val%2 = 0) = b := by cases b <;> simp [chosen,index] <;> omega
  rw [e]
  congr 2
  exact Fin.ext a

theorem one (l : Level α k) (i : Fin k) (b : Bool) :
    play (branch l b) (timer i.val) = timer (l.next b i).val := by
  rw [branch,splitCode,seq,Timer.table,seq,selects]
  exact (Timer.table _ (chosen i b)).trans (congrArg timer (merge l i b))

def run (v : α → Bool) (q : Fin k) (ls : List (Level α k)) :=
  ls.foldl (fun i l => l.next (v l.var) i) q
def compile (v : α → Bool) (ls : List (Level α k)) :=
  ls.flatMap fun l => branch l (v l.var)

theorem process (v : α → Bool) (q : Fin k) (ls : List (Level α k)) :
    play (compile v ls) (timer q.val) = timer (run v q ls).val := by
  induction ls generalizing q with
  | nil => rfl
  | cons l r ih =>
    rw [compile,List.flatMap_cons,seq,one]
    exact ih _

def program (q : Fin k) (accept : Fin k → Bool) (ls : List (Level α k)) (v : α → Bool) :=
  setup q ++ (compile v ls ++ Timer.ending accept)

theorem result (q : Fin k) (accept : Fin k → Bool) (ls : List (Level α k)) (v : α → Bool) :
    acceptState (runProgram startState (program q accept ls v)) = accept (run v q ls) := by
  have e : ∀ s, acceptState s = finalMode (compress s) := by
    intro s
    cases s <;> rfl
  rw [e,one_counter]
  change finalMode (play _ _) = _
  rw [program,seq,starts,seq,process,Timer.ends]

theorem machine (q : Fin k) (accept : Fin k → Bool) (ls : List (Level α k))
    (v : α → Bool) (x : Word) :
    HaltsFrom (TM.ofCode 4 2 3854597411) 0 (FIFO.input startState (program q accept ls v) x) ↔
      accept (run v q ls) = true := by
  rw [FIFO.machine,result]

theorem single (q : Fin k) (accept : Fin k → Bool) (ls : List (Level α k))
    (v : α → Bool) (x : Word) :
    ∃ y, J (FIFO.packed startState (program q accept ls v) x) (some y) ∧
      y[4]? = some (if accept (run v q ls) then O else I) := by
  rw [← result q accept ls v]
  exact FIFO.fifth _ _ _

def levelWidth (k : Nat) := blockWidth k + 234 + blockWidth (2*k)

theorem splitWidth (k : Nat) : width (splitCode k) = blockWidth k := by
  rw [splitCode,Timer.emit,width_table]
  · rw [blockWidth,show 274+148*(2*k) = 274+296*k by omega]
  intro i hi
  rw [widen,dif_pos hi]
  change 2*i+1+(k-1-i) ≤ 2*k
  omega

theorem size (l : Level α k) (b : Bool) : width (branch l b) = levelWidth k := by
  have g : ∀ i, mergeIndex l i ≤ 2*k := by
    intro i
    unfold mergeIndex
    have := (l.next (decide (i.val%2 = 0)) ⟨i.val/2, by omega⟩).isLt
    omega
  have s : width (pick b) = 234 := by cases b <;> rfl
  rw [branch,width_add,width_add,splitWidth,s,width_emit _ g,levelWidth,Nat.add_assoc]

theorem length (q : Fin k) (accept : Fin k → Bool) (ls : List (Level α k)) (v : α → Bool) :
    width (program q accept ls v) =
      216 + 2 * blockWidth k + levelWidth k * ls.length := by
  have core : width (compile v ls) = levelWidth k * ls.length := by
    induction ls with
    | nil => rfl
    | cons l r ih =>
      change width (branch l (v l.var) ++ compile v r) = _
      rw [width_add,size,ih,List.length_cons,Nat.mul_succ,Nat.add_comm]
  have g : ∀ i, (if accept i then 0 else 1) ≤ k := by
    intro i
    have := q.isLt
    split <;> omega
  rw [program,setup,Timer.ending,width_add,width_add,width_add,width_add,
    width_emit _ (fun _ => Nat.le_of_lt q.isLt),core,width_emit _ g,
    show width [arm] = 158 by rfl,show width [clock] = 58 by rfl]
  omega

def here (cs : List Command) := Formula.stream (script cs)

theorem here_append (cs ds : List Command) :
    here (cs ++ ds) = here cs ++ here ds := by
  simp only [here,script,List.flatMap_append,Formula.stream_append]

/-- Selector plus and minus lanes refer to a bit and its complement. -/
def lane (a b : Fin 2) : Sum (Fin 2) Bool :=
  if a = b then .inl a else .inr (decide (a = O))

def selector : Formula.Template Bool :=
  List.zipWith lane (here (pick false)) (here (pick true))
def readLane (b positive : Bool) := if positive then b else !b

set_option maxRecDepth 32000
set_option maxHeartbeats 2000000
theorem layout (b : Bool) : Formula.load (readLane b) selector = here (pick b) := by
  cases b <;> decide +kernel

theorem occurrences : selector.count (.inr true) = 41 ∧ selector.count (.inr false) = 39 := by
  decide +kernel

def tag (a : α) : Formula.Template Bool → Formula.Template (α × Bool)
  | [] => []
  | .inl b :: p => .inl b :: tag a p
  | .inr s :: p => .inr (a,s) :: tag a p

def readVar (v : α → Bool) (x : α × Bool) := readLane (v x.1) x.2

theorem read_tag (v : α → Bool) (a : α) (p : Formula.Template Bool) :
    Formula.load (readVar v) (tag a p) = Formula.load (readLane (v a)) p := by
  induction p with
  | nil => rfl
  | cons b p ih =>
    cases b <;> simp only [tag,Formula.load,ih,readVar]

def level (l : Level α k) : Formula.Template (α × Bool) :=
  Formula.lit (here (splitCode k)) ++ (tag l.var selector ++
    Formula.lit (here (Timer.emit (mergeIndex l))))

theorem load_level (l : Level α k) (v : α → Bool) :
    Formula.load (readVar v) (level l) = here (branch l (v l.var)) := by
  rw [level,Formula.load_append,Formula.load_append,Formula.load_lit,Formula.load_lit,
    read_tag,layout,branch,here_append,here_append]

def left (q : Fin k) (accept : Fin k → Bool) (ls : List (Level α k)) :=
  Formula.lit (here (setup q)) ++ (ls.flatMap level ++
    Formula.lit (here (Timer.ending accept) ++ Formula.stream closeOp ++ [I,I,I]))

theorem layout_left (q : Fin k) (accept : Fin k → Bool) (ls : List (Level α k))
    (v : α → Bool) :
    Formula.load (readVar v) (left q accept ls) =
      Formula.stream (script (program q accept ls v) ++ closeOp) ++ [I,I,I] := by
  have core : Formula.load (readVar v) (ls.flatMap level) = here (compile v ls) := by
    induction ls with
    | nil => rfl
    | cons l r ih =>
      rw [List.flatMap_cons,Formula.load_append,load_level,ih]
      exact (here_append _ _).symm
  rw [left,Formula.load_append,Formula.load_append,core,Formula.load_lit,Formula.load_lit,
    Formula.stream_append]
  change _ = here (program q accept ls v) ++ _ ++ _
  simp only [program,here_append,List.append_assoc]

theorem template (q : Fin k) (accept : Fin k → Bool) (ls : List (Level α k))
    (v : α → Bool) (x : Word) :
    HaltsFrom (TM.ofCode 4 2 3854597411) 0
      (Tape.atL (Formula.load (readVar v) (left q accept ls)) (chunk 0 (encode startState x))) ↔
      accept (run v q ls) = true := by
  rw [layout_left]
  exact machine _ _ _ _ _

end Decidability.M4N2.Gliders.Scan.T19.Power.Branch
