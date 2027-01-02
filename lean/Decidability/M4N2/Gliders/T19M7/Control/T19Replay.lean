import Decidability.M4N2.Gliders.T19M7.Control.T19Formula

/-!
# Replaying stored instructions

Two scripts leave the same visible prefix and write different records
behind it. A later script can traverse all the records. Their effects
are composed in the order they were written.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Replay

open Utmost Control Formula

variable {p q d w x y z : Word}

theorem pushed (n : Nat) (h : Acts (put I n p) x y) : Acts p (put I n x) y := by
  induction n generalizing x with
  | zero => exact h
  | succ n ih =>
    rw [put] at h
    cases h with
    | push t => rw [put,← put_end]; exact ih t

theorem called (n : Nat) (h : Acts (put O n p) x y) :
    ∃ z, Many n x (some z) ∧ Acts p z y := by
  induction n generalizing x with
  | zero => exact ⟨_,.nil _,h⟩
  | succ n ih =>
    rw [put] at h
    cases h with
    | call a t =>
      obtain ⟨z,e,u⟩ := ih t
      exact ⟨z,.cons a e,u⟩

/-- The known prefix w turns the pending script p into d. -/
def Converts (p w d : Word) : Prop :=
  ∀ {x y}, Acts d x y → Acts p (w ++ x) y

theorem here (d : Word) : Converts d [] d := fun h => h

theorem push (h : Converts p (I :: w) d) : Converts (I :: p) w d :=
  fun a => .push (h a)

theorem base (r : Nat) (h : Converts p (even r w) d) :
    Converts (O :: p) (put I (2*r) (O :: w)) d := by
  intro t y a
  rw [put_append,List.cons_append]
  apply Acts.call (J.zero r (w ++ t))
  have g := h a
  rw [even,gap,put_append,List.cons_append] at g
  exact g

theorem nest (r s : Nat) (h : Converts (O :: put I s (put O (r+1) (I :: p))) w d) :
    Converts (O :: p) (arg r s w) d := by
  intro t y a
  have g := h a
  cases g with
  | call j h =>
    obtain ⟨z,d,v⟩ := called (r+1) (pushed s h)
    cases v with
    | push v =>
      rw [arg,put_append,chunk,List.cons_append,put_append,List.cons_append]
      exact .call (.call _ _ j d) v

def peel : Nat → Word → Word → Option Word
  | 0, _, _ => none
  | _+1, p, [] => some p
  | _+1, [], _ :: _ => none
  | n+1, b :: p, a :: w => do
    if b = I then return ← peel n p (I :: a :: w)
    let (m,t) ← runLength I (a :: w)
    if m%2 = 0 then return ← peel n p (even (m/2) t)
    let (s,x) ← runLength O t
    peel n (O :: put I s (put O (m/2+1) (I :: p))) x

theorem peel_ok (n : Nat) (h : peel n p w = some d) : Converts p w d := by
  induction n generalizing p w with
  | zero => contradiction
  | succ n ih =>
    cases w with
    | nil => cases h; exact here _
    | cons a w =>
      cases p with
      | nil => contradiction
      | cons b p =>
        rw [peel] at h
        rcases bit b with rfl | rfl
        · simp only [show O ≠ I by decide,if_false,Option.bind_eq_bind] at h
          cases g : runLength I (a :: w) with
          | none => rw [g] at h; contradiction
          | some v =>
            obtain ⟨m,t⟩ := v
            rw [g] at h
            simp only [Option.bind_some] at h
            rw [Control.read g (show I ≠ O by decide)]
            split at h
            · rw [show m = 2*(m/2) by omega]
              exact base _ (ih h)
            · cases r : runLength O t with
              | none => rw [r] at h; contradiction
              | some u =>
                obtain ⟨s,x⟩ := u
                rw [r] at h
                rw [Control.read r (show O ≠ I by decide),
                  show m = 2*(m/2)+1 by omega,put,← put_end]
                exact nest (m/2) s (ih (w := x) h)
        · exact push (ih h)

def write : Bool → Word
  | false => [I,I,I,O,O,O,I,I,I,O,I,I,O,O,I] -- 000TTT000T00TT0
  | true => [I,I,I,I,I,O,I,O,I,O,I,I,O,O,I,I,I,O] -- 00000T0T0T00TT000T

def record : Bool → Word
  | false => [I,O,O,I,O,I,O,I,I,O,I,O,O,O,I,O,O,O,I,O,I] -- 100101011010001000101
  | true => [I,O,O,I,O,I,O,I,I,I,I,O,I,O,I,I,I,O,I,I,I,I,O,I] -- 100101011110101110111101

def action : Bool → Word
  | false => [O,I,I,O,I,I,I,I,I,O,I,I,I,I,O,I,I] -- T00T00000T0000T00
  | true => [O,O,I,O,O,I,O,I,I,O,I,I,I,I,O,I,I] -- TT0TT0T00T0000T00

def flag : Bool → Word
  | false => [I,I,I,O,O,O,O,I,O,O,O,I,O,O,O,I,O] -- 11100001000100010
  | true => [I,I,O,O,O,O,O,O,I,O] -- 1100000010

def trigger : Word := [I,O,O,O,I,O,I,O,I,I,O] -- 0TTT0T0T00T
def after : Word := [O,I,I,O,I,I,I,I,I,O,I,I,I,O,I,I,O,I,I,O,I,O,I,O,I] -- T00T00000T000T00T00T0T0T0
def endTest : Word := [I,O,I,O,I,O,I,I] -- 0T0T0T00

def update (b i : Bool) : Bool := if b then true else !i

theorem store (b : Bool) (x : Word) :
    Acts (write b) (state 3 ++ x) (state 3 ++ (record b ++ x)) := by
  rw [← List.append_assoc]
  exact run_ok (n := 24) ((by decide +kernel : ∀ c : Bool, runPrefix 24 (write c)
    (state 3) = some (state 3 ++ record c)) b) x

theorem load_record (b : Bool) :
    Converts [O] (record b) (O :: action b) :=
  peel_ok 32 ((by decide +kernel : ∀ c : Bool,
    peel 32 [O] (record c) = some (O :: action c)) b)

set_option maxRecDepth 8192 in
theorem start_read : Converts trigger (state 3) (O :: after) :=
  peel_ok 180 (by decide +kernel)

theorem process (b i : Bool) : Sends (action b) (flag i) (flag (update b i)) :=
  passed ((by decide +kernel : ∀ c j : Bool,
    passes (action c) (flag j) (flag (update c j))) b i)

theorem seed : Sends [O] (flag false) (flag false) := passed (by decide +kernel)

theorem finish (b : Bool) :
    Sends (after ++ endTest) (flag b) (state (test b 0).val) :=
  passed ((by decide +kernel : ∀ c : Bool,
    passes (after ++ endTest) (flag c) (state (test c 0).val)) b)

def logs (l : List Bool) := l.flatMap record

/-- Lists in the statement are in storage order, newest first. -/
def writes : List Bool → Word
  | [] => []
  | b :: l => writes l ++ write b

def value : List Bool → Bool
  | [] => false
  | b :: l => update b (value l)

theorem written (l : List Bool) (x : Word) :
    Acts (writes l) (state 3 ++ x) (state 3 ++ (logs l ++ x)) := by
  induction l with
  | nil => exact .nil _
  | cons b l ih =>
    rw [writes,logs,List.flatMap_cons,List.append_assoc]
    exact ih.append (store b _)

theorem lift_script (h : Converts p w d) (a : Sends d x y) : Sends p (w ++ x) y := by
  obtain ⟨r,g⟩ := a
  exact ⟨r,fun t => by rw [List.append_assoc]; exact h (g t)⟩

theorem read_logs (l : List Bool) :
    Sends [O] (logs l ++ flag false) (flag (value l)) := by
  induction l with
  | nil => exact seed
  | cons b l ih =>
    rw [logs,List.flatMap_cons,List.append_assoc]
    exact lift_script (load_record b) (ih.thenDo (process b (value l)))

def reader := trigger ++ endTest

theorem recover (l : List Bool) : Sends reader
    (state 3 ++ (logs l ++ flag false)) (state (test (value l) 0).val) := by
  obtain ⟨r,h⟩ := (read_logs l).thenDo (finish (value l))
  refine ⟨r,fun t => ?_⟩
  have a := h t
  change Acts ((O :: after) ++ endTest) _ _ at a
  obtain ⟨_,u,v⟩ := a.parts
  rw [List.append_assoc]
  exact (start_read u).append v

def prepared (l : List Bool) (x : Word) : Tape 2 :=
  Tape.atL (stream reader ++ [I,I,I]) (chunk 0 (state 3 ++ (logs l ++ (flag false ++ x))))

theorem stored_iff (l : List Bool) (x : Word) :
    HaltsFrom (table .t19) 0 (prepared l x) ↔ value l = true := by
  obtain ⟨r,h⟩ := recover l
  have t := placement (h x) [I,I,I]
  rw [List.append_assoc,List.append_assoc] at t
  exact (halts_iff t).trans (detect (value l) _)

def input (l : List Bool) (x : Word) : Tape 2 :=
  Tape.atL (stream (writes l ++ reader) ++ [I,I,I]) (chunk 0 (state 3 ++ (flag false ++ x)))

theorem stored_after (l : List Bool) (x : Word) :
    Reaches (table .t19) (.running 0 (input l x)) (.running 0 (prepared l x)) := by
  rw [input,stream_append,List.append_assoc]
  exact placement (written l (flag false ++ x)) _

theorem machine (l : List Bool) (x : Word) :
    HaltsFrom (TM.ofCode 4 2 3854597411) 0 (input l x) ↔ value l = true := by
  change HaltsFrom (TM.ofCode 4 2 (code .t19)) 0 _ ↔ _
  rw [← code_eq,TM.ofCode_code]
  exact (halts_iff (stored_after l x)).trans (stored_iff l x)

def history (b : Bool) : Nat → List Bool
  | 0 => if b then [true,false] else [false,true]
  | n+1 => false :: false :: history b n

theorem saved (b : Bool) (n : Nat) : value (history b n) = b := by
  induction n with
  | zero => cases b <;> rfl
  | succ n ih =>
    rw [history,value,value,ih]
    cases b <;> rfl

def payload (b : Bool) := logs (history b 0)
def padding : Nat → Word
  | 0 => []
  | n+1 => record false ++ record false ++ padding n

theorem size_padding (n : Nat) : (padding n).length = 42*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [padding,List.length_append,List.length_append,ih,
      show (record false).length = 21 by rfl,Nat.mul_succ]
    omega

theorem address (b : Bool) (n : Nat) :
    logs (history b n) = padding n ++ payload b := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [history,logs,List.flatMap_cons,List.flatMap_cons,← show logs (history b n) =
      (history b n).flatMap record by rfl,ih,padding,List.append_assoc,List.append_assoc]

theorem same_size (b : Bool) : (payload b).length = 45 := by cases b <;> rfl

theorem distinguish_payload : payload false ≠ payload true := by decide +kernel

/-- After writing, both choices have the same head and full left tape.
The first 20+42n cells to the right agree too. The differing region is
only 45 cells long. A fixed reader recovers the bit at any depth. -/
theorem deep (n : Nat) :
    ∃ (l : Word) (a : Fin 2) (w : Word), w.length = 20 + 42*n ∧
      ∀ b x, let t : Tape 2 := ⟨l,a,w ++ (payload b ++ (flag false ++ x))⟩
            (Reaches (table .t19) (.running 0 (input (history b n) x)) (.running 0 t)) ∧
            (HaltsFrom (table .t19) 0 t ↔ b = true) := by
  refine ⟨(stream reader ++ [I,I,I]).tail,(stream reader ++ [I,I,I]).headD O,
    chunk 0 (state 3 ++ padding n),?_,?_⟩
  · rw [chunk,put,List.length_cons,List.length_cons,List.length_append,size_padding,
      show (state 3).length = 18 by rfl]
    omega
  · intro b x
    have h := stored_after (history b n) x
    have k := stored_iff (history b n) x
    rw [saved] at k
    rw [prepared,address,List.append_assoc] at h k
    dsimp only
    rw [chunk,put,List.cons_append,List.cons_append,List.append_assoc]
    exact ⟨h,k⟩

/-! ## A nine-bit record which is reproduced by its own action -/

def token : Word := [I,I,O,I,O,I,O,I,I] -- 110101011
def transport : Word := [I,O,O] -- 0TT
def printToken : Word := [I,O,I,I,O,I,I] -- 0T00T00
def frame : Word := [I,I,I,I,I,I,O,O,O,O,I,O,O,O,I,O,I,O] -- 111111000010001010
def endWord : Bool → Word
  | false => [O,I,I,I,I,I,O,O,O,O,I,O,O] -- 0111110000100
  | true => [I,I,O,O,O,O,O,I,I,I,O,O,O] -- 1100000111000

theorem self_read : Converts transport token (transport ++ printToken) := by
  apply push
  apply nest 1 0
  apply base 0
  apply base 0
  apply base 0
  apply push
  apply nest 0 1
  apply base 0
  apply push
  apply nest 0 1
  apply nest 0 0
  apply nest 0 0
  intro t y h
  change Acts (I :: O :: O :: printToken) t y at h
  cases h with
  | push a => exact a

theorem self_print (x : Word) :
    Acts printToken (frame ++ x) (frame ++ (token ++ x)) := by
  rw [← List.append_assoc]
  exact run_ok (n := 24) (by decide +kernel) x

theorem terminal (b : Bool) (x : Word) :
    Acts transport (endWord b ++ x) (frame ++ x) :=
  run_ok (n := 24) ((by decide +kernel : ∀ a : Bool,
    runPrefix 24 transport (endWord a) = some frame) b) x

def row : Nat → Word
  | 0 => []
  | n+1 => token ++ row n

theorem preserved (n : Nat) (b : Bool) (x : Word) :
    Acts transport (row n ++ (endWord b ++ x)) (frame ++ (row n ++ x)) := by
  induction n with
  | zero => exact terminal b _
  | succ n ih =>
    rw [row,List.append_assoc,List.append_assoc]
    exact self_read (ih.append (self_print _))

end Decidability.M4N2.Gliders.Scan.T19.Power.Replay
