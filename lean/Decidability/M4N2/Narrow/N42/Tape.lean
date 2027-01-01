import Utmost.Exempt
import Utmost.Cell
import Decidability.M4N2.Narrow.N42.Scan

/-!
# Following #42's right scans on the tape

The two nested calls of the twice rule have shorter inputs.
A scan with no return halts or runs right on blanks.
-/

namespace Decidability.M4N2.Narrow.N42


open Utmost Tag

/-- Standard-format TM (4, 2): `0LB---_0RC0LD_1RB0LA_1LB0LC` -/
def machine : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .step ⟨0, by omega⟩ .L ⟨1, by omega⟩
  | 0, 1 => .halt
  | 1, 0 => .step ⟨0, by omega⟩ .R ⟨2, by omega⟩
  | 1, 1 => .step ⟨0, by omega⟩ .L ⟨3, by omega⟩
  | 2, 0 => .step ⟨1, by omega⟩ .R ⟨1, by omega⟩
  | 2, 1 => .step ⟨0, by omega⟩ .L ⟨0, by omega⟩
  | 3, 0 => .step ⟨1, by omega⟩ .L ⟨1, by omega⟩
  | 3, 1 => .step ⟨0, by omega⟩ .L ⟨2, by omega⟩
  | _, _ => .halt

def closed := Mitm.ofTables 4 2 1 2 [0,0] [0,1,1,1] 272

theorem closed_check : closed.check machine = true := by decide +kernel

abbrev Settles (s) := Rank.Reaches machine (Rank.settled closed) s

def state : Tag → Fin 4
  | a => 0
  | b => 1
  | c => 2
  | d => 3

def exit (q : Tag) (l w : Word) : Config 4 2 := .running (state q) (Tape.atL l w)
def start (l x : Word) : Config 4 2 := .running 1 (Tape.atR l (T x))
def back (q l y) := exit q l (pad q y)
def Done (x) := ∀ l, Settles (start l x)

theorem cross {q r} (i : Inc q r) (l w) :
    Reaches machine (back q (I :: l) w) (back r l w) :=
  ⟨1,by cases i <;> cases l <;> rfl⟩

theorem enter (l x) : Reaches machine (start l (T x)) (start (P l) x) :=
  ⟨2,rfl⟩

theorem retry (l y) : Reaches machine (back d (P l) y) (start (I :: l) y) :=
  ⟨2,rfl⟩

theorem enterOne (l x) : Reaches machine (start l (I :: x)) (start (I :: l) x) :=
  ⟨5,rfl⟩

theorem Scan.sound {x q y} (s : Scan x q y) (l) :
    Reaches machine (start l x) (back q l y) := by
  induction s generalizing l with
  | hit => exact ⟨7,by cases l <;> rfl⟩
  | one _ f ih => exact (enterOne _ _).trans ((ih _).trans (cross f _ _))
  | pass _ ih | fill _ ih =>
    exact (enter _ _).trans ((ih _).trans ⟨2,by cases l <;> rfl⟩)
  | twice _ _ f ih jh =>
    exact (enter _ _).trans ((ih _).trans ((retry _ _).trans
      ((jh _).trans (cross f _ _))))

theorem next {x} (s : Done x ∨ ∃ q y, Scan x q y) :
    (∀ l, Settles (start (I :: l) x)) ∨
    ∃ q r y, Scan x q y ∧ Inc q r := by
  rcases s with f | ⟨q,y,g⟩
  · exact .inl fun _ => f _
  cases q with
  | a => exact .inl fun l => Rank.reaches_of_reaches (g.sound _) ⟨1,rfl⟩
  | b => exact .inr ⟨_,_,_,g,.bd⟩
  | d => exact .inr ⟨_,_,_,g,.dc⟩
  | c => exact .inr ⟨_,_,_,g,.ca⟩

theorem total (x) : Done x ∨ ∃ q y, Scan x q y := by
  generalize e : List.length x = n
  induction n using Nat.strongRecOn generalizing x with
  | _ n prev =>
    match x with
    | [] => exact .inl fun l => ⟨2,by
        change closed.nonhalt (closed.classL (P l)) 1 0 0 = true
        obtain ⟨hl,_,hd,_⟩ := closed.wellFormed_spec 2 (Mitm.wellFormed_of_check closed_check)
        have h : closed.classL (P l) < 1 := closed.classL_lt hl hd _
        rw [show closed.classL (P l) = 0 by omega]
        rfl⟩
    | i :: x =>
      rcases bit i with rfl | rfl
      case inr =>
        rcases next (prev x.length (by simp at e; omega) x rfl) with f | ⟨_,_,_,g,t⟩
        · exact .inl fun l => Rank.reaches_of_reaches (enterOne _ _) (f l)
        · exact .inr ⟨_,_,.one g t⟩
      match x with
      | [] => exact .inl fun l => ⟨3,by
          change closed.nonhalt (closed.classL (Z (P l))) 2 0 0 = true
          obtain ⟨hl,_,hd,_⟩ := closed.wellFormed_spec 2 (Mitm.wellFormed_of_check closed_check)
          have h : closed.classL (Z (P l)) < 1 := closed.classL_lt hl hd _
          rw [show closed.classL (Z (P l)) = 0 by omega]
          rfl⟩
      | j :: x =>
        rcases bit j with rfl | rfl
        case inr => exact .inr ⟨_,_,.hit⟩
        simp at e
        rcases prev x.length (by omega) x rfl with f | ⟨q,y,g⟩
        · exact .inl fun l => Rank.reaches_of_reaches (enter _ _) (f _)
        cases q with
        | b => exact .inr ⟨_,_,.pass g⟩
        | c => exact .inr ⟨_,_,.fill g⟩
        | a =>
          exact .inl fun l => Rank.reaches_of_reaches
            ((enter _ _).trans (g.sound _)) ⟨1,rfl⟩
        | d =>
          have h : y.length + 1 = x.length + 2 := g.length_eq
          rcases next (prev y.length (by omega) y rfl) with f | ⟨_,_,_,u,t⟩
          · exact .inl fun l => Rank.reaches_of_reaches
              ((enter _ _).trans ((g.sound _).trans (retry _ _))) (f l)
          · exact .inr ⟨_,_,.twice g u t⟩

end Decidability.M4N2.Narrow.N42
