import Decidability.M4N2.Narrow.N22.Scan
import Utmost.Exempt
import Utmost.Cell

/-!
# Realizing the scans of #22

The unexamined right word is a parameter. On a scan that
doesn't return, either B halts or A runs left on blanks.
-/

namespace Decidability.M4N2.Narrow.N22

open Utmost Out

/-- Standard-format TM (4, 2): `1LA0LB_0LC---_1LA0RD_0RD1RC` -/
def machine : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | 0, 1 => .step ⟨0, by omega⟩ .L ⟨1, by omega⟩
  | 1, 0 => .step ⟨0, by omega⟩ .L ⟨2, by omega⟩
  | 1, 1 => .halt
  | 2, 0 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | 2, 1 => .step ⟨0, by omega⟩ .R ⟨3, by omega⟩
  | 3, 0 => .step ⟨0, by omega⟩ .R ⟨3, by omega⟩
  | 3, 1 => .step ⟨1, by omega⟩ .R ⟨2, by omega⟩
  | _, _ => .halt

def closed := Mitm.ofTables 4 2 2 2 [0,1,1,1] [0,1,1,1] 0x10001003

theorem closed_check : closed.check machine = true := by decide +kernel

abbrev Settles (s) := Rank.Reaches machine (Rank.settled closed) s

def A (x r : Word) : Config 4 2 := .running 0 (Tape.atL x r)
def C (x r : Word) : Config 4 2 := .running 2 (Tape.atR x r)
def D (x r : Word) : Config 4 2 := .running 3 (Tape.atR x r)

def back : Out → Word → Config 4 2
  | d x, r => D (O :: x) r
  | c x, r => C (P x) r

theorem left (r) : Settles (A [] r) := by
  obtain ⟨_,hr,_,hd,_⟩ := closed.wellFormed_spec 2 (Mitm.wellFormed_of_check closed_check)
  have f : ∀ i : Fin 2, closed.nonhalt 0 0 0 i.val = true := by decide +kernel
  exact ⟨0,f ⟨_,closed.classR_lt hr hd r⟩⟩

theorem right (x) : Settles (D x []) := by
  obtain ⟨hl,_,hd,_⟩ := closed.wellFormed_spec 2 (Mitm.wellFormed_of_check closed_check)
  have f : ∀ i : Fin 2, closed.nonhalt i.val 3 0 0 = true := by decide +kernel
  exact ⟨0,f ⟨_,closed.classL_lt hl hd x⟩⟩

theorem cross (a r) : Reaches machine (back a (I :: r)) (back (turn a) r) :=
  ⟨1,by cases a <;> cases r <;> rfl⟩

theorem enter (x r) : Reaches machine (A (P (O :: x)) r) (A x (I :: O :: O :: r)) :=
  ⟨3,by cases x <;> rfl⟩

theorem again (x r) : Reaches machine (D (O :: x) (I :: O :: r)) (A (P x) (I :: r)) :=
  ⟨2,rfl⟩

theorem Scan.sound {x a} (s : Scan x a) (r) : Reaches machine (A x r) (back a r) := by
  induction s generalizing r with
  | @zero w _ _ ih =>
    exact Reaches.trans ⟨1,by cases w <;> rfl⟩ ((ih (I :: r)).trans (cross _ _))
  | hit => exact ⟨5, by cases r <;> rfl⟩
  | first _ ih =>
    exact (enter _ _).trans ((ih _).trans ⟨3, by cases r <;> rfl⟩)
  | second _ _ ih jh =>
    exact (enter _ _).trans ((ih _).trans ((again _ _).trans
      ((jh _).trans ⟨2, by cases r <;> rfl⟩)))
  | third _ _ _ ih jh kh =>
    exact (enter _ _).trans ((ih _).trans ((again _ _).trans
      ((jh _).trans ((again _ _).trans ((kh _).trans (cross _ _))))))

def Done (x) := ∀ r, Settles (A x r)

theorem total (w) : Done w ∨ ∃ a, Scan w a := by
  generalize e : List.length w = n
  induction n using Nat.strongRecOn generalizing w with
  | _ n prev =>
    match w with
    | [] => exact .inl left
    | i :: w =>
      rcases bit i with rfl | rfl
      · rcases prev w.length (by simp at e; omega) w rfl with f | ⟨_,g⟩
        · exact .inl fun r => Rank.reaches_of_reaches ⟨1,by cases w <;> rfl⟩ (f (I :: r))
        · exact .inr ⟨_,.zero g⟩
      match w with
      | [] => exact .inl fun r => Rank.reaches_of_reaches ⟨3,rfl⟩ (left (I :: O :: O :: r))
      | j :: w =>
        rcases bit j with rfl | rfl
        case inr => exact .inl fun _ => ⟨2,rfl⟩
        match w with
        | [] => exact .inl fun r => Rank.reaches_of_reaches ⟨3,rfl⟩ (left (I :: O :: O :: r))
        | k :: w =>
          rcases bit k with rfl | rfl
          case inr => exact .inr ⟨_,.hit⟩
          simp only [List.length_cons] at e
          rcases prev w.length (by omega) w rfl with f | ⟨a,g⟩
          · exact .inl fun r => Rank.reaches_of_reaches (enter _ _) (f _)
          cases a with
          | c => exact .inr ⟨_,.first g⟩
          | d y =>
            have l : y.length + 1 = w.length := g.length_eq
            have p (r) := (enter _ r).trans ((g.sound _).trans (again _ _))
            rcases prev (P y).length (by simp [P]; omega) (P y) rfl with f | ⟨b,h⟩
            · exact .inl fun r => Rank.reaches_of_reaches (p r) (f _)
            cases b with
            | c => exact .inr ⟨_,.second g h⟩
            | d z =>
              have m : z.length + 1 = (P y).length := h.length_eq
              rcases prev (P z).length (by simp [P] at *; omega) (P z) rfl with f | ⟨_,u⟩
              · exact .inl fun r => Rank.reaches_of_reaches
                  ((p r).trans ((h.sound _).trans (again _ _))) (f _)
              · exact .inr ⟨_,.third g h u⟩

end Decidability.M4N2.Narrow.N22
