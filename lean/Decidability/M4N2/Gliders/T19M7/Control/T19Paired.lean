import Decidability.M4N2.Gliders.T19M7.Control.T19Fence

/-!
# An effective obstruction to suffix-tolerant T19 programs

On every input beginning in A, simultaneous halting with and without
a one at the end of the right word is decidable. When both halt, every
extension to the right halts. This holds in all four
states, including a start in D on the final cell.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Paired

open Utmost Live Control

variable {l w v y x z : Word} {k : Nat}

def answer (k : Nat) (y : Word) : Out :=
  if k = 0 ∧ y.head? = some O then .d y else .a (put I k (I :: y))

theorem result (h : J w (some y)) (k : Nat) :
    Run (chunk k w) (answer k y) := by
  cases k with
  | succ k =>
    rw [answer,if_neg (by omega),put,put_end]
    exact start (sound h) k
  | zero =>
    have u : H _ _ := sound h
    cases u with
    | a t =>
      rw [answer]
      split
      · rename_i e
        have g : y.head? = some O := e.2
        generalize f : some y = b at h
        cases h with
        | eof r => have := LongGap.unique t (Eval.back 0 (pairs_d Eval.blank r)); contradiction
        | zero r v =>
          have := LongGap.unique t (Eval.back 0 (pairs_d (Eval.zero v) r))
          contradiction
        | @call v u a r s _ _ =>
          cases a with
          | none => contradiction
          | some x =>
            cases f
            simp [I,O] at g
        | _ => contradiction
      · exact t
    | d t =>
      obtain ⟨n,u,rfl,e⟩ := d_form t
      cases n with
      | zero => rcases e with ⟨e,_⟩ | e <;> simp [chunk,put,O,I] at e
      | succ n =>
        rw [Nat.mul_succ] at *
        rw [answer,if_pos ⟨rfl,rfl⟩]
        exact t

def scan : Word → Out
  | [] => .done
  | i :: r =>
    if i = O then .d (I :: r)
    else match runLength O r with
      | none => .done
      | some (n,u) => match prefixJ u.length u with
        | none => .done
        | some z => answer n z

def plus (t : Word) : Out → Out
  | .done => .done
  | .a z => .a (z ++ t)
  | .d z => .d (z ++ t)

theorem ans_ext (h : prefixJ w.length w = some y) (n : Nat) (t : Word) :
    Run (chunk n (w ++ t)) (plus t (answer n y)) := by
  have e := Space.prefix_cost _ h
  have d : (y ++ t).head? = y.head? := by
    cases y with
    | nil => rw [List.length_nil] at e; exfalso; omega
    | cons => rfl
  have a := result (prefix_ok _ h t) n
  unfold answer at *
  rw [d] at a
  by_cases f : n = 0 ∧ y.head? = some O
  · rw [if_pos f] at a ⊢; exact a
  · rw [if_neg f] at a ⊢
    rw [plus,put_append,List.cons_append]
    exact a

theorem zeros (n : Nat) : runLength O (put O n []) = none := by
  induction n with
  | zero => rfl
  | succ n ih => simp [runLength,put,ih]

theorem on_chunk (n : Nat) (u : Word) : scan (chunk n u) =
    match prefixJ u.length u with
    | none => .done
    | some z => answer n z := by
  rw [chunk,scan,if_neg (show I ≠ O by decide),Space.read_all (show O ≠ I by decide)]

theorem stable (h : scan w ≠ .done) (t : Word) :
    Run (w ++ t) (plus t (scan w)) := by
  cases w with
  | nil => exact (h rfl).elim
  | cons i w =>
    rcases bit i with rfl | rfl
    · exact .zero _
    rcases Scan.split w with ⟨n,rfl⟩ | ⟨n,u,rfl⟩
    · simp [scan,zeros,O,I] at h
    · rw [on_chunk] at h ⊢
      cases a : prefixJ u.length u with
      | none => rw [a] at h; exact (h rfl).elim
      | some y =>
        rw [ List.cons_append,put_append,List.cons_append]
        exact ans_ext a _ _

theorem paired_scan (h : Halts M (S w l)) (g : Halts M (S (w ++ [I]) l)) :
    scan w ≠ .done := by
  cases w with
  | nil => exact (glide _ _ g).elim
  | cons i w =>
    rcases bit i with rfl | rfl
    · intro t; contradiction
    rcases Scan.split w with ⟨n,rfl⟩ | ⟨n,u,rfl⟩
    · exact (glide _ _ ((halts_iff (glide_over .t19 n [] (O :: l))).mp h)).elim
    · have a := (chunk_returns n u).mp (necessary h)
      rw [List.cons_append,put_append,List.cons_append] at g
      have b := (chunk_returns n (u ++ [I])).mp (necessary g)
      obtain ⟨v,t⟩ := (Fence.check0 _).mp ⟨a,b⟩
      rw [Space.probe,Nat.add_zero,put,List.append_nil] at t
      rw [on_chunk,t]
      simp only [answer]
      split <;> intro e <;> contradiction

/-- A positive answer covers every suffix. A negative answer rules out
one of two concrete right endings. -/
structure Good (b : Bool) (c : Word → Config 4 2) : Prop where
  needed : Halts M (c []) → Halts M (c [I]) → b = true
  sufficient : b = true → ∀ t, Halts M (c t)

variable {j : Bool} {c d : Word → Config 4 2}

theorem Good.pre (h : Good j d) (p : ∀ t, Reaches M (c t) (d t)) : Good j c :=
  ⟨fun a b => h.needed ((halts_iff (p _)).mp a) ((halts_iff (p _)).mp b),
   fun a t => (p t).halts_of (h.sufficient a t)⟩

theorem Good.yes (h : ∀ t, Halts M (c t)) : Good true c := ⟨fun _ _ => rfl,fun _ => h⟩
theorem Good.no (h : ¬ Halts M (c [])) : Good false c :=
  ⟨fun a => (h a).elim,by intro h; contradiction⟩

structure Checks where
  a : Word → Bool
  c : Word → Bool
  d : Word → Bool

def Checks.s (r : Checks) (w : Word) : Bool :=
  match scan w with
  | .done => false
  | .a x => r.a x
  | .d x => r.d x

structure Correct (l : Word) (r : Checks) : Prop where
  a : ∀ x, Good (r.a x) (fun t => A (x ++ t) l)
  c : ∀ x, Good (r.c x) (fun t => C (x ++ t) l)
  d : ∀ x, Good (r.d x) (fun t => D (x ++ t) l)

theorem Correct.s {r : Checks} (h : Correct l r) (w : Word) :
    Good (r.s w) (fun t => S (w ++ t) l) := by
  rw [Checks.s]
  cases e : scan w with
  | done =>
    refine ⟨fun a b => ?_,by intro h; contradiction⟩
    rw [List.append_nil] at a
    exact (paired_scan a b e).elim
  | a z =>
    apply (h.a z).pre
    intro t
    have q := stable (w := w) (by rw [e]; intro g; contradiction) t
    rw [e] at q
    exact q.sound l
  | d z =>
    apply (h.d z).pre
    intro t
    have q := stable (w := w) (by rw [e]; intro g; contradiction) t
    rw [e] at q
    exact q.sound l

def left : Word → Checks
  | [] => ⟨fun _ => false,fun _ => false,fun _ => false⟩
  | i :: l =>
    let r := left l
    if i = O then ⟨fun x => r.a (I :: x),r.d,fun x => r.a (I :: I :: x)⟩
    else ⟨r.s,fun _ => true,fun x => r.c (O :: O :: x)⟩

theorem left_ok (l : Word) : Correct l (left l) := by
  induction l with
  | nil =>
    have a (x : Word) : ¬ Halts M (A x []) := escape _ _
    have d (x : Word) : ¬ Halts M (D x []) := fun h =>
      a _ ((halts_iff (zeroD .t19 x [])).mp h)
    exact ⟨fun x => Good.no (a _), fun x =>
      Good.no (fun h => d _ ((halts_iff ⟨1,rfl⟩).mp h)),fun x => Good.no (d _)⟩
  | cons i l ih =>
    rcases bit i with rfl | rfl
    · exact ⟨fun x => (ih.a _).pre (fun _ => zeroA _ _ _),
        fun x => (ih.d _).pre (fun _ => ⟨1,by cases l <;> rfl⟩),
        fun x => (ih.a _).pre (fun _ => zeroD _ _ _)⟩
    · exact ⟨fun x => (ih.s _).pre (fun _ => oneA _ _ _),
        fun _ => Good.yes (fun _ => ⟨1,rfl⟩),
        fun x => (ih.c _).pre (fun _ => ⟨1,by cases l <;> rfl⟩)⟩

def stateB (l : Word) : Word → Bool
  | [] => false
  | i :: r =>
    if i = O then (left l).c (I :: r)
    else match runLength O r with
      | none => false
      | some (n,u) => (left (I :: put O n l)).s u

theorem stateB_ok (l w : Word) : Good (stateB l w) (fun t => B (w ++ t) l) := by
  cases w with
  | nil => exact ⟨fun _ h => (glide _ _ h).elim,by intro u; contradiction⟩
  | cons i w =>
    rcases bit i with rfl | rfl
    · exact ((left_ok l).c _).pre (fun _ => ⟨1,by cases l <;> rfl⟩)
    rcases Scan.split w with ⟨n,rfl⟩ | ⟨n,u,rfl⟩
    · rw [stateB,if_neg (show I ≠ O by decide),zeros]
      apply Good.no
      rw [List.append_nil]
      exact fun q => glide _ _ ((halts_iff (glide_over .t19 n [] l)).mp q)
    · rw [stateB,if_neg (show I ≠ O by decide),Space.read_all (show O ≠ I by decide)]
      apply ((left_ok (I :: put O n l)).s u).pre
      intro t
      rw [List.cons_append,put_append,List.cons_append]
      exact chunk_step _ _ _ _

theorem ones (l : Word) (n : Nat) : (left l).a (put I n []) = false := by
  induction l generalizing n with
  | nil => rfl
  | cons i l ih =>
    rcases bit i with rfl | rfl
    · exact ih (n+1)
    change (left l).s (put I n []) = false
    cases n with
    | zero => rfl
    | succ n =>
      cases n with
      | zero => rfl
      | succ n =>
        change (left l).s (chunk 0 (put I n [])) = false
        have h : runLength I (put I n []) = none := by
          clear ih
          induction n with
          | zero => rfl
          | succ n ih => simp [runLength,put,ih]
        rw [Checks.s,on_chunk]
        cases (put I n []).length with
        | zero => rfl
        | succ k => rw [prefixJ,h]; rfl

theorem stateD_empty (l : Word) : Good false
    (fun t => .running 3 ⟨l,O,t⟩) := by
  have a : Reaches M (.running 3 ⟨l,O,[]⟩) (A [I,I] l) := ⟨3,by cases l <;> rfl⟩
  have b : Reaches M (.running 3 ⟨l,O,[I]⟩) (A [I,I,I] l) := ⟨7,by cases l <;> rfl⟩
  refine ⟨fun h g => ?_,by intro u; contradiction⟩
  have e := ((left_ok l).a (put I 2 [])).needed ((halts_iff a).mp h) ((halts_iff b).mp g)
  rw [ones] at e
  exact e

def stateD (t : Tape 2) : Bool :=
  if t.head = O then match t.right with
    | [] => false
    | i :: r => (left (i :: O :: t.left)).a r
  else (left t.left).c (O :: t.right)

def check (q : Fin 4) (t : Tape 2) : Bool :=
  match q.val with
  | 0 => (left (t.head :: t.left)).a t.right
  | 1 => stateB t.left (t.head :: t.right)
  | 2 => (left (t.head :: t.left)).c t.right
  | _ => stateD t

def extend (t : Tape 2) (u : Word) : Tape 2 := {t with right := t.right ++ u}
def initial (q : Fin 4) (t : Tape 2) (u : Word) : Config 4 2 :=
  .running q (extend t u)

theorem correct (q : Fin 4) (t : Tape 2) : Good (check q t) (initial q t) := by
  obtain ⟨l,i,r⟩ := t
  have cases4 : ∀ q : Fin 4, q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by decide
  rcases cases4 q with rfl | rfl | rfl | rfl
  · exact (left_ok _).a _
  · exact stateB_ok l (i :: r)
  · exact (left_ok _).c _
  rcases bit i with rfl | rfl
  · cases r with
    | nil => exact stateD_empty l
    | cons i r => exact ((left_ok (i :: O :: l)).a r).pre (fun _ => ⟨1,rfl⟩)
  · exact ((left_ok l).c (O :: r)).pre (fun _ => ⟨1,by cases l <;> rfl⟩)

theorem empty (t : Tape 2) : extend t [] = t := by simp [extend]

theorem paired (q : Fin 4) (t : Tape 2) :
    check q t = true ↔
      HaltsFrom T19Machine q t ∧ HaltsFrom T19Machine q (extend t [I]) := by
  rw [machine_eq]
  have h := correct q t
  have a : initial q t [] = .running q t := by rw [initial,empty]
  change _ ↔ Halts M (.running q t) ∧ Halts M (initial q t [I])
  exact ⟨fun e => ⟨a ▸ h.sufficient e [],h.sufficient e [I]⟩,
    fun ⟨b,c⟩ => h.needed (a.symm ▸ b) c⟩

theorem all (q : Fin 4) (t : Tape 2) :
    check q t = true ↔ ∀ u, HaltsFrom T19Machine q (extend t u) := by
  constructor
  · rw [machine_eq]
    exact (correct q t).sufficient
  · intro h
    exact (paired _ _).mpr ⟨empty t ▸ h [],h [I]⟩

def pad (t : Tape 2) (n : Nat) : Tape 2 := extend t (put O n [])
def bump (c : Config 4 2) (u : Word) : Config 4 2 :=
  match c with
  | .running q t => .running q (extend t u)
  | .halted t => .halted (extend t u)

theorem halt_bump (c : Config 4 2) (u : Word) :
    (bump c u).isHalted = c.isHalted := by cases c <;> rfl

theorem bump_empty (c : Config 4 2) : bump c [] = c := by cases c <;> simp [bump,empty]

def Exact (c : Config 4 2) := ∀ u, Halts M (bump c u)

theorem exact_at (q : Fin 4) (t : Tape 2) :
    Exact (.running q t) ↔ check q t = true := by
  rw [all,machine_eq]
  rfl

theorem blocked (q : Fin 4) (l : Word) (i : Fin 2)
    (a : Exact (.running q ⟨l,i,[]⟩)) {b j} (d : M.trans q i = .step b .R j) : False := by
  have g := (exact_at _ _).mp a
  have cases4 : ∀ q : Fin 4, q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by decide
  rcases cases4 q with rfl | rfl | rfl | rfl <;> rcases bit i with rfl | rfl <;>
    first | exact Bool.false_ne_true g | cases d

theorem step_bump {c : Config 4 2} (h : Exact c) (u : Word) :
    step M (bump c u) = bump (step M c) u := by
  cases c with
  | halted => rfl
  | running q t =>
    obtain ⟨l,i,r⟩ := t
    simp only [bump,extend,step]
    cases a : M.trans q i with
    | halt => rfl
    | step b dir j =>
      cases dir with
      | L => cases l <;> rfl
      | R =>
        cases r with
        | nil => exact (blocked q l i h a).elim
        | cons => rfl

theorem lockstep {c : Config 4 2} (h : Exact c) (n : Nat) (u : Word) :
    run M n (bump c u) = bump (run M n c) u := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [Utmost.run,Utmost.run,step_bump h]
    apply ih
    intro v
    rw [← step_bump h]
    exact (halts_iff (Reaches.of_step rfl)).mp (h v)

/-- Adding explicit trailing blanks does not change the halting time. -/
theorem one_blank (n : Nat) (c : Config 4 2) :
    (Utmost.run M n (bump c [O])).isHalted = (Utmost.run M n c).isHalted := by
  induction n generalizing c with
  | zero => exact halt_bump _ _
  | succ n ih =>
    rw [Utmost.run,Utmost.run]
    cases c with
    | halted t => exact ih (.halted t)
    | running q t =>
      obtain ⟨l,i,r⟩ := t
      simp only [bump,extend,step]
      cases a : M.trans q i with
      | halt => exact ih (.halted ⟨l,i,r⟩)
      | step b dir j =>
        cases dir with
        | L =>
          cases l with
          | nil => exact ih (.running j ⟨[],O,b :: r⟩)
          | cons m l => exact ih (.running j ⟨l,m,b :: r⟩)
        | R =>
          cases r with
          | nil => rfl
          | cons m r => exact ih (.running j ⟨b :: l,m,r⟩)

theorem extend_twice (t : Tape 2) (u v : Word) :
    extend (extend t u) v = extend t (u ++ v) := by simp [extend,List.append_assoc]

theorem pad_extend (t : Tape 2) (n : Nat) (u : Word) :
    extend (pad t n) u = extend t (put O n u) := by
  rw [pad,extend_twice,put_append,List.nil_append]

theorem pad_time (q : Fin 4) (t : Tape 2) (n i : Nat) :
    (Utmost.run M n (.running q (pad t i))).isHalted =
      (Utmost.run M n (.running q t)).isHalted := by
  induction i with
  | zero => rw [pad,put,empty]
  | succ i ih =>
    have e : pad t (i+1) = extend (pad t i) [O] := by
      rw [pad_extend,put_end]
      rfl
    rw [e]
    exact (one_blank n (.running q (pad t i))).trans ih

theorem pad_halts (q : Fin 4) (t : Tape 2) (i : Nat) :
    HaltsFrom T19Machine q (pad t i) ↔ HaltsFrom T19Machine q t := by
  rw [machine_eq]
  unfold HaltsFrom Halts
  simp only [pad_time]

theorem margin (q : Fin 4) (t : Tape 2) (k : Nat) :
    check q (pad t k) = true ↔ HaltsFrom T19Machine q t ∧
      HaltsFrom T19Machine q (extend t (put O k [I])) := by
  rw [paired,pad_halts,pad_extend]

theorem grows {q : Fin 4} {t : Tape 2} {m n : Nat}
    (h : check q (pad t m) = true) (le : m ≤ n) : check q (pad t n) = true := by
  rw [all] at h ⊢
  intro u
  have a := h (put O (n-m) u)
  rw [pad_extend,← put_add,show m+(n-m)=n by omega] at a
  rw [pad_extend]
  exact a

theorem tolerant {α : Type} (P : α → Prop) (q : α → Fin 4) (t : α → Tape 2)
    (b : α → Nat) (h : ∀ a, HaltsFrom T19Machine (q a) (t a) ↔ P a)
    (g : ∀ a, P a → ∃ k ≤ b a, HaltsFrom T19Machine (q a) (extend (t a) (put O k [I])))
    (a : α) : check (q a) (pad (t a) (b a)) = true ↔ P a := by
  constructor
  · intro p
    exact (h _).mp ((margin _ _ _).mp p).1
  · intro e
    obtain ⟨k,le,p⟩ := g _ e
    exact grows ((margin _ _ _).mpr ⟨(h _).mpr e,p⟩) le

/-- Does the next step read a cell beyond the explicitly stored right side? -/
def movesOut : Config 4 2 → Bool
  | .halted _ => false
  | .running q t =>
    match M.trans q t.head with
    | .step _ .R _ => t.right.isEmpty
    | _ => false

def stays : Nat → Config 4 2 → Bool
  | 0, _ => true
  | n+1, c => !(movesOut c) && stays n (step M c)

theorem avoids {c : Config 4 2} (h : Exact c) (n : Nat) : stays n c = true := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [stays,Bool.and_eq_true]
    constructor
    · cases c with
      | halted => rfl
      | running q t =>
        obtain ⟨l,i,r⟩ := t
        rw [movesOut]
        cases p : M.trans q i with
        | halt => rfl
        | step b dir j =>
          cases dir with
          | L => rfl
          | R =>
            cases r with
            | nil => exact (blocked q l i h p).elim
            | cons => rfl
    · apply ih
      intro u
      rw [← step_bump h]
      exact (halts_iff (Reaches.of_step rfl)).mp (h u)

theorem fixed {c : Config 4 2} {n : Nat} (h : stays n c = true) (u : Word) :
    Utmost.run M n (bump c u) = bump (Utmost.run M n c) u := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [stays,Bool.and_eq_true] at h
    have e : step M (bump c u) = bump (step M c) u := by
      cases c with
      | halted => rfl
      | running q t =>
        obtain ⟨l,i,r⟩ := t
        simp only [bump,extend,step]
        cases a : M.trans q i with
        | halt => rfl
        | step b dir j =>
          cases dir with
          | L => cases l <;> rfl
          | R =>
            cases r with
            | nil =>
              have p := h.1
              rw [movesOut,a] at p
              contradiction
            | cons => rfl
    rw [Utmost.run,Utmost.run,e]
    exact ih h.2

theorem reached {q : Fin 4} {t : Tape 2} {n : Nat}
    (h : (Utmost.run M n (.running q t)).isHalted = true) :
    check q t = true ↔ stays n (.running q t) = true := by
  rw [← exact_at]
  constructor
  · intro g; exact avoids g _
  · intro p u
    exact ⟨n,by rw [fixed p,halt_bump,h]⟩

theorem long_tape (n : Nat) (q : Fin 4) (t : Tape 2) (e : n ≤ t.right.length) :
    stays n (.running q t) = true := by
  induction n generalizing q t with
  | zero => rfl
  | succ n ih =>
    obtain ⟨l,a,r⟩ := t
    change n+1 ≤ r.length at e
    cases r with
    | nil => contradiction
    | cons i r =>
      rw [List.length_cons] at e
      rw [stays,movesOut,step]
      cases u : M.trans q a with
      | halt =>
        have z : ∀ j, stays j (.halted ⟨l,a,i :: r⟩) = true := by
          intro j
          induction j with
          | zero => rfl
          | succ j ih => exact ih
        exact z _
      | step b dir s =>
        cases dir with
        | R => exact ih s ⟨b :: l,i,r⟩ (Nat.le_of_succ_le_succ e)
        | L =>
          cases l with
          | nil => exact ih s ⟨[],O,b :: i :: r⟩ (by simp only [List.length_cons]; omega)
          | cons m l => exact ih s ⟨l,m,b :: i :: r⟩ (by simp only [List.length_cons]; omega)

theorem first {q : Fin 4} {t : Tape 2} {k : Nat}
    (h : check q (pad t k) = true) :
    ∃ i ≤ k, ∀ j, check q (pad t j) = true ↔ i ≤ j := by
  induction k with
  | zero =>
    exact ⟨0,Nat.le_refl _,fun _ => ⟨fun _ => Nat.zero_le _,grows h⟩⟩
  | succ k ih =>
    cases a : check q (pad t k) with
    | true =>
      obtain ⟨i,p,b⟩ := ih a
      exact ⟨_,Nat.le.step p,b⟩
    | false =>
      refine ⟨_,Nat.le_refl (k+1),fun j => ⟨fun g => ?_,grows h⟩⟩
      rcases Nat.lt_or_ge j (k+1) with r | r
      · have d := grows g (Nat.le_of_lt_succ r)
        rw [a] at d
        contradiction
      exact r

theorem finite {q : Fin 4} {t : Tape 2} (h : HaltsFrom T19Machine q t) :
    ∃ k, check q (pad t k) = true := by
  rw [machine_eq] at h
  obtain ⟨k,e⟩ := h
  refine ⟨k,(reached ((pad_time _ _ _ k).trans e)).mpr (long_tape _ _ _ ?_)⟩
  simp only [pad,extend,List.length_append,length_put,List.length_nil]
  omega

theorem cutoff {q : Fin 4} {t : Tape 2} (h : HaltsFrom T19Machine q t) :
    ∃ i, ∀ j, (HaltsFrom T19Machine q (extend t (put O j [I])) ↔ i ≤ j) ∧
      (∀ u, i ≤ j → HaltsFrom T19Machine q (extend t (put O j u))) := by
  obtain ⟨k,g⟩ := finite h
  obtain ⟨i,_,p⟩ := first g
  refine ⟨i,fun j => ⟨?_,fun u e => ?_⟩⟩
  · rw [← p j,margin]
    exact ⟨fun a => ⟨h,a⟩,And.right⟩
  · rw [← pad_extend]
    exact (all _ _).mp ((p j).mpr e) u

end Decidability.M4N2.Gliders.Scan.T19.Power.Paired
