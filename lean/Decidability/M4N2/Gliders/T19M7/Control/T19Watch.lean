import Decidability.M4N2.Gliders.T19M7.Control.T19Handlers

/-!
# An obstruction to deciding by additive summaries

A finite summary of a word is compositional under concatenation.
Each position may use the summaries of both its prefix and its suffix.
Combine the contributions commutatively and allow any final predicate of
that result and the finite summary of the entire word.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Watch

open Utmost Counter Handlers

variable {α : Type} {k : Nat}

structure Observer (β : Type) (k : Nat) (α : Type) where
  view : List β → Fin k
  mul : Fin k → Fin k → Fin k
  mult : ∀ a b, view (a ++ b) = mul (view a) (view b)
  add : α → α → α
  comm : ∀ x y, add x y = add y x
  read : Fin k → List β → Fin k → α
  join : ∀ l u v r, read (view l) (u ++ v) (view r) =
    add (read (view l) u (view (v ++ r))) (read (view (l ++ u)) v (view r))
  accept : Fin k → α → Prop

variable (f : Observer Op k α) {u v w : Prog}

def test {β : Type} (f : Observer β k α) (p : List β) := f.accept (f.view p) (f.read (f.view []) p (f.view []))

theorem exchange (e : f.view u = f.view v)
    (a : f.view (w ++ u) = f.view w) (b : f.view (u ++ w) = f.view w) :
    test f (w ++ ((u ++ v) ++ w)) ↔ test f (w ++ ((v ++ u) ++ w)) := by
  have a' : f.view (w ++ v) = f.view w := by rw [f.mult,← e,← f.mult,a]
  have b' : f.view (v ++ w) = f.view w := by rw [f.mult,← e,← f.mult,b]
  have m : f.view (u ++ v) = f.view (v ++ u) := by rw [f.mult,f.mult,e]
  have p : f.view ((u ++ v) ++ w) = f.view ((v ++ u) ++ w) := by
    rw [f.mult,m,← f.mult]
  have q : f.view (w ++ (u ++ v)) = f.view (w ++ (v ++ u)) := by
    rw [f.mult,m,← f.mult]
  have t : f.read (f.view w) (u ++ v) (f.view w) =
      f.read (f.view w) (v ++ u) (f.view w) := by
    rw [f.join,f.join,a,b,a',b',f.comm]
  rw [test,test,f.mult,p,← f.mult,f.join,f.join [] w ((v ++ u) ++ w) [],
    List.nil_append,List.append_nil,List.append_nil,p,f.join w (u ++ v) w [],
    f.join w (v ++ u) w [],List.append_nil,q,t]

def copies (p : Prog) : Nat → Prog
  | 0 => []
  | n+1 => p ++ copies p n

theorem copies_add (p : Prog) (n m : Nat) :
    copies p (n+m) = copies p n ++ copies p m := by
  induction n with
  | zero => rw [Nat.zero_add]; rfl
  | succ n ih => rw [Nat.succ_add,copies,ih,copies,List.append_assoc]

theorem repeat_view (p : Prog)
    (h : ∀ i j, f.view (copies p i) = f.view (copies p (i+(j+1))) → False) : False := by
  apply Row.finite k (fun n => f.view (copies p n))
  intro i j e
  rcases Nat.lt_trichotomy i j with a | rfl | a
  · exact (h i (j-i-1) (by rw [show i+(j-i-1+1) = j by omega]; exact e)).elim
  · rfl
  · exact (h j (i-j-1) (by rw [show j+(i-j-1+1) = i by omega]; exact e.symm)).elim

abbrev up (n : Nat) := copies [.up] n
abbrev down (n : Nat) := copies [.down] n

theorem higher (n m : Nat) (p : Prog) :
    Safe m (up n ++ p) ↔ Safe (m+n) p := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih =>
    change Safe (m+1) (up n ++ p) ↔ _
    rw [ih,show m+1+n=m+(n+1) by omega]

theorem lower (n m : Nat) (p : Prog) :
    Safe m (down n ++ p) ↔ n ≤ m ∧ Safe (m-n) p := by
  induction n generalizing m with
  | zero => exact ⟨fun h => ⟨Nat.zero_le _,h⟩,fun h => h.2⟩
  | succ n ih =>
    cases m with
    | zero => exact ⟨False.elim,fun h => (Nat.not_succ_le_zero _ h.1).elim⟩
    | succ m =>
      change Safe m (down n ++ p) ↔ _
      rw [ih,Nat.succ_le_succ_iff,Nat.succ_sub_succ_eq_sub]

abbrev mid (n : Nat) := up n ++ down n

theorem balanced (n m : Nat) (p : Prog) :
    Safe m (mid n ++ p) ↔ Safe m p := by
  rw [mid,List.append_assoc,higher,lower,Nat.add_sub_cancel]
  exact ⟨And.right,fun h => ⟨by omega,h⟩⟩

theorem neutral (n m i : Nat) (p : Prog) :
    Safe m (copies (mid n) i ++ p) ↔ Safe m p := by
  induction i with
  | zero => rfl
  | succ i ih => rw [copies,List.append_assoc,balanced,ih]

theorem contrary (b d i j : Nat) (hd : 0 < d) :
    let n := b+d
    let w := copies (mid n) i
    let u := (up (n+d) ++ down n) ++ copies (mid n) j
    let v := (up b ++ down n) ++ copies (mid n) j
    Safe 0 (w ++ ((u ++ v) ++ w)) ∧ ¬ Safe 0 (w ++ ((v ++ u) ++ w)) := by
  let n := b+d
  have root : Safe 0 (copies (mid n) i) := by
    have t := (neutral n 0 i []).mpr trivial
    rw [List.append_nil] at t
    exact t
  dsimp only
  constructor
  · rw [neutral,List.append_assoc,List.append_assoc,List.append_assoc,higher,lower,
      neutral,List.append_assoc,List.append_assoc,higher,lower]
    refine ⟨by omega,by omega,?_⟩
    rw [show 0+(b+d+d)-(b+d)+b-(b+d) = 0 by omega,neutral]
    exact root
  · rw [neutral,List.append_assoc,List.append_assoc,List.append_assoc,higher,lower]
    intro h
    omega

theorem impossible (h : ∀ p : Prog, test f p ↔ Safe 0 p) : False := by
  apply repeat_view f [.up]
  intro b d t
  let n := b+(d+1)
  have e : f.view (up b) = f.view (up n) := t
  have g : f.view (up (n+(d+1))) = f.view (up n) := by
    unfold up
    rw [copies_add,f.mult]
    change f.mul (f.view (up n)) _ = _
    rw [← e,← f.mult]
    change f.view (copies [.up] b ++ _) = _
    rw [← copies_add]
    exact e.symm
  apply repeat_view f (mid n)
  intro i j r
  let w := copies (mid n) i
  let u := (up (n+(d+1)) ++ down n) ++ copies (mid n) j
  let v := (up b ++ down n) ++ copies (mid n) j
  have x : f.view u = f.view (copies (mid n) (j+1)) := by
    rw [copies]
    unfold u mid
    rw [f.mult,f.mult,g,← f.mult,← f.mult]
  have equal : f.view u = f.view v := by
    rw [x,copies]
    unfold v mid
    rw [f.mult,f.mult,← e,← f.mult,← f.mult]
  have a : f.view (w ++ u) = f.view w := by
    rw [f.mult,x,← f.mult]
    unfold w
    rw [← copies_add,← r]
  have c : f.view (u ++ w) = f.view w := by
    rw [f.mult,x,← f.mult]
    unfold w
    rw [← copies_add,Nat.add_comm,← r]
  have z := exchange f equal a c
  rw [h,h] at z
  have t := contrary b (d+1) i j (Nat.succ_pos d)
  exact t.2 (z.mp t.1)

theorem no_counter_observer
    (h : ∀ p : Prog, test f p ↔ HaltsFrom (TM.ofCode 4 2 3854597411) 0 (Counter.input p)) :
    False := impossible f fun p => (h p).trans (Counter.machine p)

theorem no_return_observer
    (h : ∀ p : Prog, test f p ↔
      Live.Success (Row.pre (Counter.code p) ++ (Row.mark ++ [I]))) :
    False := impossible f fun p => (h p).trans (Counter.single p)

variable {β : Type} (o : Observer β k α)

def surround (a b : List β) : Observer β k α where
  view := o.view
  mul := o.mul
  mult := o.mult
  add := o.add
  comm := o.comm
  read l u r := o.read (o.mul (o.view a) l) u (o.mul r (o.view b))
  join l u v r := by
    simp only [← o.mult]
    rw [o.join]
    simp only [List.append_assoc]
  accept v t := o.accept (o.mul (o.view a) (o.mul v (o.view b)))
    (o.add (o.read (o.view []) a (o.mul v (o.view b)))
      (o.add t (o.read (o.mul (o.view a) v) b (o.view []))))

theorem surround_test (a b w : List β) :
    test (surround o a b) w ↔ test o (a ++ (w ++ b)) := by
  simp only [test,surround,← o.mult,List.append_nil,List.nil_append]
  rw [o.join,List.nil_append,List.append_nil,o.join a w b [],List.append_nil]

variable (e : Prog → List β) (flip : ∀ p q, e (p ++ q) = e q ++ e p)

def reverseCode : Observer Op k α where
  view p := o.view (e p)
  mul x y := o.mul y x
  mult p q := by rw [flip,o.mult]
  add := o.add
  comm := o.comm
  read l u r := o.read r (e u) l
  join l u v r := by
    rw [flip,flip,flip,o.join,o.comm]
  accept := o.accept

include flip in
theorem encoded (a b : List β)
    (h : ∀ p : Prog, test o (a ++ (e p ++ b)) ↔ Safe 0 p) : False := by
  apply impossible (reverseCode (surround o a b) e flip)
  intro p
  have hempty : e [] = [] := by
    have t := congrArg List.length (flip [] [])
    rw [List.append_nil,List.length_append] at t
    exact List.eq_nil_of_length_eq_zero (by omega)
  simp only [test,reverseCode,hempty]
  change test (surround o a b) (e p) ↔ _
  exact (surround_test o a b _).trans (h p)

open Formula

theorem revWire (p q : Prog) :
    Formula.wire (Counter.code (p ++ q)) =
      Formula.wire (Counter.code q) ++ Formula.wire (Counter.code p) := by
  rw [Counter.code,List.flatMap_append,wire_append]
  rfl

theorem revStream (p q : Prog) :
    (stream (Counter.code (p ++ q))).reverse =
      (stream (Counter.code q)).reverse ++ (stream (Counter.code p)).reverse := by
  rw [Counter.code,List.flatMap_append,stream_append,List.reverse_append]
  rfl

variable (obs : Observer (Fin 2) k α)

theorem no_bit_return (h : ∀ w, test obs w ↔ Live.Success w) : False := by
  apply encoded obs (fun p => Formula.wire (Counter.code p)) revWire [I]
    ([O,I] ++ (Row.mark ++ [I]))
  intro p
  rw [h,← Counter.single p]
  simp only [Row.pre,List.cons_append,List.nil_append,List.append_assoc]

/-- Only the strict left tape varies. The head reads one in A, and the
word strictly to the right of the head is fixed. -/
def start (w : Word) : Tape 2 := ⟨w.reverse,I,chunk 0 (Row.header ++ [I])⟩

theorem no_bit_halt
    (h : ∀ w, test obs w ↔ HaltsFrom (TM.ofCode 4 2 3854597411) 0 (start w)) : False := by
  let c := stream (inc ++ Row.sweep)
  have hc : c = I :: c.tail := rfl
  apply encoded obs (fun p => (stream (Counter.code p)).reverse) revStream [I,I,I] c.tail.reverse
  intro p
  rw [h,show Safe 0 p ↔ Safe 0 (.up :: .down :: p) from Iff.rfl,
    ← Counter.machine (.up :: .down :: p)]
  have he : Counter.code (.up :: .down :: p) = (inc ++ Row.sweep) ++ Counter.code p := by
    rw [List.append_assoc]; rfl
  rw [Counter.input,start,he,stream_append,List.append_assoc,List.reverse_append,
    List.reverse_append,List.reverse_reverse,List.reverse_reverse]
  rfl

end Decidability.M4N2.Gliders.Scan.T19.Power.Watch
