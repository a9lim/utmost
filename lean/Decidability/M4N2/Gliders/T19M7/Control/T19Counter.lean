import Decidability.M4N2.Gliders.T19M7.Control.T19Row

/-!
# An unbounded counter in T19

Both increment and checked decrement are fixed instruction blocks.
The machine halts exactly if all prefixes of the instruction stream
leave the counter nonnegative.
-/

namespace Decidability.M4N2.Gliders.Scan.T19.Power.Counter

open Utmost Control Formula Row

variable {p q l w x y z : Word}

def cell : Word := [I,O,O,I,O,I,I,I,I,O,I,I,I,I,O,O,I,O,O,O,O,O,I,O,O,O,I,O,O,O,I,O,O,O,I,O] -- 100101111011110010000010001000100010
def inc : Word := [O,I,I,O,O,I,I,O,I,I,O,I,I,I,O,I,I,O,O,I,I,I,O,O,I,I] -- T00TT00T00T000T00TT000TT00

theorem size : (stream inc).length = 36 ∧ (stream sweep).length = 26 := ⟨rfl,rfl⟩

theorem write (x : Word) :
    Acts inc (header ++ x) (header ++ (cell ++ x)) := by
  rw [← List.append_assoc]
  exact run_ok (n := 48) (by decide +kernel) x

theorem read (x : Word) :
    Acts [O] (cell ++ x) (header ++ (record 2 ++ x)) := by
  rw [← List.append_assoc]
  exact run_ok (n := 48) (by decide +kernel) x

theorem replay (xs : Row) (x : Word) :
    Acts [O] (records xs ++ (cell ++ x)) (header ++ (records xs ++ (record 2 ++ x))) := by
  induction xs with
  | nil => exact read _
  | cons b xs ih =>
    rw [records_cons,List.append_assoc,List.append_assoc]
    exact Replay.peel_ok 100 (readRecord b) (ih.append (store b _))

theorem erase (xs : Row) (x : Word) : Acts sweep (data xs (cell ++ x))
    (data (1 :: 2 :: xs) (record 2 ++ x)) := by
  rw [data,data,records_cons,records_cons,List.append_assoc,List.append_assoc]
  exact Replay.peel_ok 200 readHeader ((replay xs x).append ((store 2 _).append (store 1 _)))

def stack : List Row → Word
  | [] => [I]
  | r :: rs => cell ++ (records r ++ stack rs)

def drop (xs ys : Row) := 1 :: 2 :: (xs ++ (2 :: ys))

theorem pop (xs ys : Row) (rs : List Row) :
    Acts sweep (data xs (stack (ys :: rs))) (data (drop xs ys) (stack rs)) := by
  have t := erase xs (records ys ++ stack rs)
  have e : records (xs ++ (2 :: ys)) = records xs ++ (record 2 ++ records ys) :=
    List.flatMap_append
  rw [data,data,drop,records_cons,records_cons,e]
  simp only [data,records_cons,List.append_assoc] at t ⊢
  exact t

inductive Op where
  | up
  | down

def block : Op → Word
  | .up => inc
  | .down => sweep

def Safe : Nat → List Op → Prop
  | _, [] => True
  | n, .up :: t => Safe (n+1) t
  | 0, .down :: _ => False
  | n+1, .down :: t => Safe n t

def code (p : List Op) := p.flatMap block

theorem accepted (xs : Row) (x : Word) :
    Halts Live.M (A (chunk 0 (data xs x)) [I,I,I]) :=
  Live.even_halts (.zero ([O,O,O,I,O,O,O,I,O,O,O,I,O] ++ (records xs ++ x))) 3

theorem execute (p : List Op) (xs : Row) (rs : List Row) :
    Halts Live.M (A (chunk 0 (data xs (stack rs))) (stream (code p) ++ [I,I,I])) ↔
      Safe rs.length p := by
  induction p generalizing xs rs with
  | nil => exact ⟨fun _ => trivial,fun _ => accepted _ _⟩
  | cons b p ih =>
    change Halts _ (A _ (stream (block b ++ code p) ++ [I,I,I])) ↔ _
    rw [stream_append,List.append_assoc]
    cases b with
    | up =>
      have t : Acts inc (data xs (stack rs)) (data [] (stack (xs :: rs))) :=
        write _
      rw [block,Formula.halts_iff (placement t _)]
      exact ih [] (xs :: rs)
    | down =>
      cases rs with
      | nil =>
        refine ⟨fun h => ?_,fun h => False.elim h⟩
        obtain ⟨_,t⟩ := essential h
        exact blocked (must xs t)
      | cons ys rs =>
        rw [block,Formula.halts_iff (placement (pop xs ys rs) _)]
        exact ih _ _

def input (p : List Op) : Tape 2 :=
  Tape.atL (stream (code p) ++ [I,I,I]) (chunk 0 (header ++ [I]))

theorem machine (p : List Op) :
    HaltsFrom (TM.ofCode 4 2 3854597411) 0 (input p) ↔ Safe 0 p := by
  rw [← show Live.M = TM.ofCode 4 2 3854597411 from Live.machine_eq.symm]
  exact execute p [] []

theorem safe_run (p : List Op) (xs : Row) (rs : List Row)
    (h : Safe rs.length p) :
    ∃ ys ts, Acts (code p) (data xs (stack rs)) (data ys (stack ts)) := by
  induction p generalizing xs rs with
  | nil => exact ⟨xs,rs,.nil _⟩
  | cons b p ih =>
    cases b with
    | up =>
      obtain ⟨ys,ts,q⟩ := ih [] (xs :: rs) h
      exact ⟨ys,ts,(write _).append q⟩
    | down =>
      cases rs with
      | nil => exact False.elim h
      | cons ys rs =>
        obtain ⟨a,b,t⟩ := ih (drop xs ys) rs h
        exact ⟨_,_,(pop _ _ _).append t⟩

theorem needs_safe (p : List Op) (xs : Row) (rs : List Row)
    (h : Acts (code p) (data xs (stack rs)) x) : Safe rs.length p := by
  induction p generalizing xs rs x with
  | nil => trivial
  | cons b p ih =>
    change Acts (block b ++ code p) _ _ at h
    obtain ⟨y,a,t⟩ := h.parts
    have same : ∀ {p x y z}, Acts p x y → Acts p x z → y = z := by
      intro p x y z h
      induction h with
      | nil => intro e; cases e; rfl
      | push _ k => intro e; cases e with | push g => exact k g
      | call j _ k =>
        intro e
        cases e with
        | call g r => cases Space.unique j g; exact k r
    cases b with
    | up =>
      cases same a (write (records xs ++ stack rs))
      exact ih [] (xs :: rs) t
    | down =>
      cases rs with
      | nil => exact blocked (must xs a)
      | cons ys rs =>
        cases same a (pop xs ys rs)
        exact ih _ rs t

theorem single (p : List Op) :
    Live.Success (pre (code p) ++ (mark ++ [I])) ↔ Safe 0 p := by
  rw [enclosed]
  have z : J (mark ++ [I]) (some (data [] (stack []))) := by
    have h := terminal [I]
    cases h with
    | call a b => cases b; exact a
  constructor
  · rintro ⟨_,x,h,t,g⟩
    cases Space.unique h z
    exact needs_safe p [] [] t
  · intro a
    obtain ⟨ys,ts,t⟩ := safe_run p [] [] a
    exact ⟨_,_,z,t,_,J.zero 2 ([O,O,O,I,O,O,O,I,O,O,O,I,O] ++ (records ys ++ stack ts))⟩

end Decidability.M4N2.Gliders.Scan.T19.Power.Counter
