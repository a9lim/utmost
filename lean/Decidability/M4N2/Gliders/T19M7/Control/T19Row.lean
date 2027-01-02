import Decidability.M4N2.Gliders.T19M7.Control.T19Live
import Decidability.M4N2.Gliders.T19M7.Control.T19Replay

/-!
# T19 reads its own records repeatedly

The same fixed script traverses any row, rewrites every record, adds two
more records and consumes a marker at the far end. This gives a count
comparison in the halting language.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Row

open Utmost Control Replay Formula

variable {p q w x y z d l : Word} {n m : Nat}

theorem put_push (s : Nat) (a : Acts p (put I s w) y) :
    Acts (put I s p) w y := by
  induction s generalizing w with
  | zero => exact a
  | succ k ih =>
    rw [put]
    apply Acts.push
    apply ih
    rw [put_end]
    exact a

theorem put_call (h : Many n w (some x)) (a : Acts p x y) :
    Acts (put O n p) w y := by
  induction n generalizing w with
  | zero => cases h; exact a
  | succ n ih =>
    cases h with
    | cons h t => exact .call h (ih t)

/-- Success requires all instructions exposed by a prefix. -/
def Requires (p w d : Word) : Prop :=
  ∀ {x y}, Acts p (w ++ x) y → Acts d x y

theorem push_back (h : Requires p (I :: w) d) : Requires (I :: p) w d := by
  intro t y g
  cases g with
  | push a => exact h a

theorem base_back (r : Nat) (h : Requires p (even r w) d) :
    Requires (O :: p) (put I (2*r) (O :: w)) d := by
  intro t y g
  rw [put_append,List.cons_append] at g
  cases g with
  | call j a =>
    have e := Space.unique j (J.zero r (w ++ t))
    cases e
    apply h
    rw [even,gap,put_append,List.cons_append]
    exact a

theorem nest_back (r s : Nat) (h : Requires (O :: put I s (put O (r+1) (I :: p))) w d) :
    Requires (O :: p) (arg r s w) d := by
  intro t y g
  rw [arg,put_append,chunk,List.cons_append,put_append,List.cons_append] at g
  cases g with
  | @call _ _ z _ j a =>
    change J (arg r s (w ++ t)) (some z) at j
    rw [Program.expand] at j
    obtain ⟨b,hb,e⟩ := j
    cases b with
    | none => contradiction
    | some u =>
      cases e
      rcases hb with ⟨_,e⟩ | ⟨v,⟨b,q,e⟩,m⟩
      · contradiction
      cases b with
      | none => contradiction
      | some x =>
        cases e
        exact h (.call q (put_push s (put_call m (.push a))))

theorem peel_back (n : Nat) (h : Replay.peel n p w = some d) : Requires p w d := by
  induction n generalizing p w with
  | zero => contradiction
  | succ n ih =>
    cases w with
    | nil => cases h; exact fun a => a
    | cons a w =>
      cases p with
      | nil => contradiction
      | cons b p =>
        rw [Replay.peel] at h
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
              exact base_back _ (ih h)
            · cases r : runLength O t with
              | none => rw [r] at h; contradiction
              | some u =>
                obtain ⟨s,x⟩ := u
                rw [r] at h
                rw [Control.read r (show O ≠ I by decide),
                  show m = 2*(m/2)+1 by omega,put,← put_end]
                exact nest_back (m/2) s (ih (w := x) h)
        · exact push_back (ih h)

def header : Word := [I,I,I,I,O,O,O,O,I,O,O,O,I,O,O,O,I,O] -- 111100001000100010
def mark : Word := [I,O,O,I,O,O,O,I,O,O,O,I,I,I,O,O] -- 1001000100011100
def sweep : Word := [O,O,I,I,O,I,O,O,I,O,I,O,I,O,O,I,I] -- TT00T0TT0T0T0TT00

def record : Fin 3 → Word
  | 0 => [I,I,I,O,O,O,O,I,O,I,O,O,I,O,O,O,I,O,O,O,I,O] -- 1110000101001000100010
  | 1 => [I,O,O,O,O,I,O,I,I,I,O,O,I,O,O,O,I,O,O,O,I,O] -- 1000010111001000100010
  | 2 => [I,O,O,O,O,I,O,I,O,O,I,O,O,O,I,O,O,O,I,O] -- 10000101001000100010

def action : Fin 3 → Word
  | 0 => [O,I,I,O,I,I,O,I,O,O,I,O,I,O,I] -- T00T00T0TT0T0T0
  | 1 => [O,I,I,O,I,I,O,I,O,I,I,I,O,O,I,I] -- T00T00T0T000TT00
  | 2 => [O,I,I,O,I,I,O,I,O,O,I,O,I,I] -- T00T00T0TT0T00

theorem terminal (x : Word) : Acts [O] (mark ++ x) (header ++ x) :=
  run_ok (n := 32) (by decide +kernel) x

theorem store (b : Fin 3) (x : Word) :
    Acts (action b) (header ++ x) (header ++ (record b ++ x)) := by
  rw [← List.append_assoc]
  exact run_ok (n := 32) ((by decide +kernel : ∀ c : Fin 3, runPrefix 32 (action c)
    header = some (header ++ record c)) b) x

theorem readRecord : ∀ b, Replay.peel 100 [O] (record b) = some (O :: action b) := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem readHeader :
    Replay.peel 200 sweep header = some (O :: (action 2 ++ action 1)) := by
  decide +kernel

abbrev Row := List (Fin 3)
def records (xs : Row) : Word := xs.flatMap record
theorem records_cons (b : Fin 3) (xs : Row) : records (b :: xs) = record b ++ records xs := rfl

theorem restore (xs : Row) (x : Word) :
    Acts [O] (records xs ++ (mark ++ x)) (header ++ (records xs ++ x)) := by
  induction xs with
  | nil => exact terminal _
  | cons b xs ih =>
    rw [records_cons,List.append_assoc,List.append_assoc]
    exact peel_ok 100 (readRecord b) (ih.append (store b _))

theorem need (xs : Row) (a : Acts (O :: p) (records xs ++ x) y) : Live.Success x := by
  induction xs generalizing p y with
  | nil =>
    cases a with
    | call t _ => exact ⟨_,t⟩
  | cons b xs ih =>
    rw [records_cons,List.append_assoc] at a
    cases a with
    | call h t =>
      have q := peel_back 100 (readRecord b) (.call h (.nil _))
      exact ih q

def data (xs : Row) (x : Word) := header ++ (records xs ++ x)

theorem advance (xs : Row) (x : Word) :
    Acts sweep (data xs (mark ++ x)) (data (1 :: 2 :: xs) x) := by
  rw [data,data,records_cons,records_cons,List.append_assoc,List.append_assoc]
  exact peel_ok 200 readHeader ((restore xs x).append ((store 2 _).append (store 1 _)))

theorem must (xs : Row) (g : Acts sweep (data xs x) y) : Live.Success x :=
  need xs (peel_back 200 readHeader g)

theorem essential (a : Halts Live.M (A (chunk 0 x) (stream p ++ l))) :
    ∃ y, Acts p x y := by
  induction p generalizing x with
  | nil => exact ⟨_,.nil _⟩
  | cons i p ih =>
    rcases bit i with rfl | rfl
    · have h : Halts Live.M (Scan.S (chunk 0 x) (O :: (stream p ++ l))) :=
        (Formula.halts_iff (oneA .t19 _ _)).mp a
      obtain ⟨y,j⟩ := Live.pair (Live.necessary h)
      obtain ⟨z,e⟩ := ih ((Formula.halts_iff (device (sound j) _)).mp a)
      exact ⟨z,.call j e⟩
    · obtain ⟨y,k⟩ := ih (x := I :: x) ((Formula.halts_iff (zeroA .t19 _ _)).mp a)
      exact ⟨y,.push k⟩

theorem blocked : ¬ Live.Success [I] := by
  rintro ⟨_,h⟩
  have g : H (chunk 0 [I]) _ := sound h
  have t : Run (chunk 0 [I]) .done := .done 0 (.last 0)
  cases g with
  | d a | a a => have := LongGap.unique a t; contradiction

def markers : Nat → Word
  | 0 => [I]
  | n+1 => mark ++ markers n

def commands : Nat → Word
  | 0 => [I,I,I]
  | m+1 => stream sweep ++ commands m

theorem lengths (m n : Nat) :
    (commands m).length = 26*m+3 ∧ (markers n).length = 16*n+1 := by
  constructor
  · induction m with
    | zero => rfl
    | succ m ih =>
      rw [commands,List.length_append,ih,show (stream sweep).length = 26 by rfl]
      omega
  · induction n with
    | zero => rfl
    | succ n ih =>
      rw [markers,List.length_append,ih,show mark.length = 16 by rfl]
      omega

def input (m n : Nat) (xs : Row) : Tape 2 :=
  Tape.atL (commands m) (chunk 0 (data xs (markers n)))

theorem compare (m n : Nat) (xs : Row) :
    Halts Live.M (A (chunk 0 (data xs (markers n))) (commands m)) ↔ m ≤ n := by
  induction m generalizing n xs with
  | zero =>
    exact ⟨fun _ => Nat.zero_le _,fun _ =>
      Live.even_halts (.zero ([O,O,O,I,O,O,O,I,O,O,O,I,O] ++ (records xs ++ markers n))) 3⟩
  | succ m ih =>
    cases n with
    | zero =>
      rw [commands]
      constructor
      · intro h
        obtain ⟨_,t⟩ := essential h
        exact (blocked (must xs t)).elim
      · intro e; exact (Nat.not_succ_le_zero _ e).elim
    | succ n =>
      rw [markers,commands,Formula.halts_iff (placement (advance xs _) _),
        ih,Nat.succ_le_succ_iff]

theorem machine (m n : Nat) (xs : Row) :
    HaltsFrom (TM.ofCode 4 2 3854597411) 0 (input m n xs) ↔ m ≤ n := by
  rw [← show Live.M = TM.ofCode 4 2 3854597411 from Live.machine_eq.symm]
  exact compare m n xs

/-- No finite set of summaries can distinguish all natural numbers. -/
theorem finite (k : Nat) (f : Nat → Fin k) (hinj : ∀ i j, f i = f j → i = j) : False := by
  induction k with
  | zero => exact Fin.elim0 (f 0)
  | succ k ih =>
    have h : ∀ i, (f (i+1)).val ≠ (f 0).val := by
      intro i e
      exact Nat.succ_ne_zero i (hinj _ _ (Fin.ext e))
    let g : Nat → Fin k := fun i =>
      ⟨if (f (i+1)).val = k then (f 0).val else (f (i+1)).val,by
        have := h i
        split <;> omega⟩
    apply ih g
    intro i j e
    have a := congrArg Fin.val e
    simp only [g] at a
    have u := h i
    have v := h j
    apply Nat.succ.inj
    apply hinj
    apply Fin.ext
    change (f (i+1)).val = (f (j+1)).val
    split at a <;> split at a <;> omega

theorem no_comparison (k : Nat) (f : Nat → Fin k) (g : Fin k → Nat → Prop)
    (h : ∀ m n, g (f m) n ↔ m ≤ n) : False := by
  apply finite k f
  intro i j e
  apply Nat.le_antisymm
  · rw [← h,e,h]; exact Nat.le_refl _
  · rw [← h,← e,h]; exact Nat.le_refl _

/-- Even with an arbitrary classifier on the right, no finite summary of
the left input including the current symbol suffices. -/
theorem no_machine_summary (k : Nat) (f : Word → Fin k) (g : Fin k → Word → Prop)
    (h : ∀ l r, g (f l) r ↔ HaltsFrom (TM.ofCode 4 2 3854597411) 0 (Tape.atL l r)) :
    False := by
  apply no_comparison k (fun m => f (commands m))
    (fun s n => g s (chunk 0 (data [] (markers n))))
  intro m n
  exact (h _ _).trans (machine m n [])

open Program

theorem unrev (h : execute p w (some x)) :
    ∃ v, J w (some v) ∧ Acts p.reverse v x := by
  induction p generalizing x with
  | nil => exact ⟨_,h,.nil _⟩
  | cons i p ih =>
    rw [List.reverse_cons]
    rcases bit i with rfl | rfl
    · change times 1 (execute p w) (some x) at h
      rcases h with ⟨_,e⟩ | ⟨_,h,t⟩
      · contradiction
      obtain ⟨v,j,a⟩ := ih h
      cases t with
      | cons b c => cases c; exact ⟨_,j,a.append (.call b (.nil _))⟩
    · change plus 1 (execute p w) (some x) at h
      obtain ⟨b,h,e⟩ := h
      cases b with
      | none => contradiction
      | some v =>
        cases e
        obtain ⟨_,j,a⟩ := ih h
        exact ⟨_,j,a.append (.push (.nil _))⟩

def pre (p : Word) : Word := I :: (Formula.wire p ++ [O,I])

theorem enclosed (p w : Word) :
    Live.Success (pre p ++ w) ↔ ∃ v x, J w (some v) ∧ Acts p v x ∧ Live.Success x := by
  have eq : pre p ++ w = I :: pack p.reverse w := by
    have e := pack_append p [] w
    rw [List.append_nil] at e
    rw [pre,List.cons_append,List.append_assoc,e]
    rfl
  rw [eq]
  constructor
  · rintro ⟨y,h⟩
    rw [compile] at h
    obtain ⟨b,t,e⟩ := h
    cases b with
    | none => contradiction
    | some z =>
      rcases t with ⟨_,e⟩ | ⟨x,g,u⟩
      · contradiction
      obtain ⟨v,j,a⟩ := unrev g
      rw [List.reverse_reverse] at a
      cases u with
      | cons r _ => exact ⟨_,_,j,a,_,r⟩
  · rintro ⟨v,x,j,a,y,g⟩
    have e := a.rev (w := w) (q := []) j
    rw [List.append_nil] at e
    refine ⟨I :: y,?_⟩
    rw [compile]
    exact ⟨_,.inr ⟨_,e,.cons g (.nil _)⟩,rfl⟩

def script : Nat → Word
  | 0 => []
  | m+1 => sweep ++ script m

theorem tested (m n : Nat) (xs : Row) :
    (∃ x, Acts (script m) (data xs (markers n)) x ∧ Live.Success x) ↔ m ≤ n := by
  induction m generalizing n xs with
  | zero =>
    exact ⟨fun _ => Nat.zero_le _,fun _ =>
      ⟨_,.nil _,_,J.zero 2 ([O,O,O,I,O,O,O,I,O,O,O,I,O] ++ (records xs ++ markers n))⟩⟩
  | succ m ih =>
    rw [script]
    constructor
    · rintro ⟨y,h,_⟩
      obtain ⟨z,a,t⟩ := h.parts
      cases n with
      | zero => exact (blocked (must xs a)).elim
      | succ n =>
        have u : ∀ {p x y z}, Acts p x y → Acts p x z → y = z := by
          intro p x y z h
          induction h with
          | nil => intro e; cases e; rfl
          | push _ k => intro e; cases e with | push g => exact k g
          | call j _ k =>
            intro e
            cases e with
            | call g r => cases Space.unique j g; exact k r
        have e := u a (advance xs (markers n))
        subst z
        exact Nat.succ_le_succ ((ih n _).mp ⟨_,t,by assumption⟩)
    · intro a
      cases n with
      | zero => exact (Nat.not_succ_le_zero _ a).elim
      | succ n =>
        obtain ⟨x,g,e⟩ := (ih n (1::2::xs)).mpr (Nat.le_of_succ_le_succ a)
        exact ⟨_,(advance xs _).append g,e⟩

theorem single (m n : Nat) :
    Live.Success (pre (script m) ++ (mark ++ markers n)) ↔ m ≤ n := by
  rw [enclosed]
  have z : J (mark ++ markers n) (some (data [] (markers n))) := by
    have h := terminal (markers n)
    cases h with
    | call a b => cases b; exact a
  constructor
  · rintro ⟨_,x,h,t,g⟩
    cases Space.unique h z
    exact (tested m n []).mp ⟨_,t,g⟩
  · intro a
    obtain ⟨_,t,g⟩ := (tested m n []).mpr a
    exact ⟨_,_,z,t,g⟩

theorem nonregular (k : Nat) (f : Word → Fin k) (g : Fin k → Word → Prop)
    (h : ∀ l r, g (f l) r ↔ Live.Success (l ++ r)) : False := by
  apply no_comparison k (fun m => f (pre (script m))) (fun s n => g s (mark ++ markers n))
  intro m n
  exact (h _ _).trans (single m n)

end Decidability.M4N2.Gliders.Scan.T19.Power.Row
