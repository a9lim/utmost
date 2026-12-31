import Decidability.M4N2.Narrow.N34

/-!
# Excursions on the way back in #34

At the start of a right scan the two cells just passed are `10`. When the
scan returns to the 0, it has one of two phases, with right word `11v`
in B or `0111v` in D. These fixed bits are implicit in the result.
A pair of 1s pushes another `10`. A 0 extends the current token by one
1, and removing that extra 1 on the way back can launch another scan.

`Scan.sound` implements these rules with the rest of the left tape
arbitrary. For totality count adjacent pairs of zeros, then cells. The
length estimate is needed only if no pair of zeros is lost.
-/

namespace Decidability.M4N2.Narrow.N34

open Utmost

abbrev O : Fin 2 := 0
abbrev I : Fin 2 := 1
abbrev Word := List (Fin 2)

theorem bit : ∀ a : Fin 2, a = O ∨ a = I := by decide

abbrev three (w : Word) : Word := I :: I :: I :: w
abbrev block (w : Word) : Word := O :: three w

inductive Out where
  | done
  | b (v : Word)
  | d (v : Word)

/-- Cross the token written by a pair of 1s. -/
def pop : Out → Out
  | .done => .done
  | .b v => .d v
  | .d v => .b (block v)

/-- A scan of the right word, with the head on its first cell in B. -/
inductive Scan : Word → Out → Prop where
  | nil : Scan [] .done
  | last : Scan [I] (.b [])
  | turn (v) : Scan (I :: O :: v) (.b v)
  | pair {w a} : Scan w a → Scan (I :: I :: w) (pop a)
  | zeroDone {w} : Scan w .done → Scan (O :: w) .done
  | zeroD {w v} : Scan w (.d v) → Scan (O :: w) (.b (three v))
  | zeroB {w v a} : Scan w (.b v) → Scan (I :: v) a → Scan (O :: w) (pop a)

abbrev Settles (c : Config 4 2) : Prop := Rank.Reaches machine (Rank.settled machineClosed) c

theorem hwf : machineClosed.wellFormed 2 = true := Mitm.wellFormed_of_check machineClosed_check

theorem classL_lt (l : Word) : machineClosed.classL l < 8 := by
  obtain ⟨hl, _, hd, _⟩ := machineClosed.wellFormed_spec 2 hwf
  exact machineClosed.classL_lt hl hd l

def start (l w : Word) : Config 4 2 := .running 1 (Tape.atR (O :: I :: l) w)
def backB (l v : Word) : Config 4 2 := .running 1 ⟨I :: l, O, I :: I :: v⟩
def backD (l v : Word) : Config 4 2 := .running 3 ⟨I :: l, O, block v⟩

/-- A return or a run already in the stopping set. -/
def Returns (c : Config 4 2) (l : Word) : Out → Prop
  | .done => Settles c
  | .b v => Reaches machine c (backB l v)
  | .d v => Reaches machine c (backD l v)

theorem Returns.pre {c c' l a} (h : Returns c' l a) (r : Reaches machine c c') :
    Returns c l a := by
  cases a with
  | done => exact Rank.reaches_of_reaches r h
  | b _ | d _ => exact r.trans h

theorem Returns.pop {c l a} (h : Returns c (O :: I :: l) a) : Returns c l (pop a) := by
  cases a with
  | done => exact h
  | b v =>
    have r : Reaches machine (backB (O :: I :: l) v) (backD l v) := ⟨2, rfl⟩
    exact Reaches.trans h r
  | d v =>
    have r : Reaches machine (backD (O :: I :: l) v) (backB l (block v)) := ⟨2, rfl⟩
    exact Reaches.trans h r

theorem start_nil (l : Word) : Settles (start l []) := by
  have closed : ∀ a : Fin 8, machineClosed.nonhalt
      (machineClosed.dL a.val 0) 1 0 0 = true := by decide +kernel
  exact ⟨0, closed ⟨_, classL_lt (I :: l)⟩⟩

theorem push (l w : Word) :
    Reaches machine (start l (I :: I :: w)) (start (O :: I :: l) w) :=
  ⟨2, by cases w <;> rfl⟩

theorem extend (l w : Word) :
    Reaches machine (start l (O :: w)) (start (I :: l) w) :=
  ⟨3, by cases w <;> rfl⟩

theorem Scan.sound {w a} (h : Scan w a) (l : Word) : Returns (start l w) l a := by
  induction h generalizing l with
  | nil => exact start_nil l
  | last => exact ⟨3, rfl⟩
  | turn v => exact ⟨3, rfl⟩
  | pair _ ih => exact (ih (O :: I :: l)).pop.pre (push l _)
  | zeroDone _ ih => exact (ih (I :: l)).pre (extend l _)
  | @zeroD w v _ ih =>
    have r : Reaches machine (backD (I :: l) v) (backB l (three v)) := ⟨7, rfl⟩
    exact ((extend l w).trans (ih (I :: l))).trans r
  | @zeroB w v a _ _ ih call =>
    have r : Reaches machine (backB (I :: l) v) (start l (three v)) := ⟨6, rfl⟩
    exact (call (O :: I :: l)).pop.pre
      ((((extend l w).trans (ih (I :: l))).trans r).trans (push l (I :: v)))

/-! ## Totality -/

/-- Count adjacent pairs of blanks, including overlaps. -/
def zz : Word → Nat
  | [] => 0
  | a :: w => zz w + if a = O ∧ w.head? = some O then 1 else 0

@[simp] theorem zz_one (w : Word) : zz (I :: w) = zz w := by
  simp [zz, show I ≠ O by decide]

@[simp] theorem zz_zero_one (w : Word) : zz (O :: I :: w) = zz w := by
  rw [zz, zz_one]
  simp [show I ≠ O by decide]

@[simp] theorem zz_zero_zero (w : Word) : zz (O :: O :: w) = zz (O :: w) + 1 := by
  rw [zz]
  simp

theorem zz_le (w : Word) : zz w ≤ zz (O :: w) := by
  rw [zz]; omega

/-- Keeping the number of blank pairs bounds the output length. -/
def Bound (w v : Word) (k : Nat) : Prop :=
  zz v ≤ zz w ∧ (zz v < zz w ∨ v.length + k ≤ w.length)

def Size (w : Word) : Out → Prop
  | .done => True
  | .b v => Bound w v 0
  | .d v => Bound w v 2

theorem Size.pop {w a} (h : Size w a) : Size (I :: I :: w) (pop a) := by
  cases a <;> simp only [Size, N34.pop, Bound, block, three, zz_one, zz_zero_one,
    List.length_cons] at * <;> first | trivial | constructor <;> omega

/-- A call returning in B with a leading 1 after the implicit bits
    can only have turned immediately if it started on a 1. -/
theorem Scan.b_one {w a} (h : Scan (I :: w) a) {v} (e : a = .b (I :: v)) :
    w = O :: I :: v := by
  cases h with
  | last => cases e
  | turn _ => cases e; rfl
  | @pair _ a _ => cases a <;> cases e

theorem lex_step {a b c d : Nat} (h : a ≤ b) (s : a = b → c < d) :
    a < b ∨ a = b ∧ c < d :=
  (Nat.lt_or_eq_of_le h).imp_right fun e => ⟨e, s e⟩

/-- A call on `1v` from the extra 1 has a smaller argument. When no
    blank pair is consumed we also need the cost of the final `pop`. -/
theorem zeroB_call {w v} (h : Scan w (.b v)) (s : Size w (.b v))
    (ih : ∀ x : Word, zz x < zz (O :: w) ∨ zz x = zz (O :: w) ∧ x.length < (O :: w).length →
      ∃ a, Scan x a ∧ Size x a) :
    ∃ a, Scan (I :: v) a ∧ Size (O :: w) (pop a) := by
  have hw := zz_le w
  have hn : 1 ≤ w.length := by cases w with
    | nil => cases h
    | cons => simp
  change Bound w v 0 at s
  unfold Bound at s
  cases v with
  | nil =>
    refine ⟨_, .last, ?_⟩
    simp only [pop, Size, Bound, List.length_cons, List.length_nil]
    constructor <;> omega
  | cons x v =>
    rcases bit x with rfl | rfl
    · refine ⟨_, .turn v, ?_⟩
      have := zz_le v
      simp only [pop, Size, Bound, List.length_cons] at *
      constructor <;> omega
    · have hsmall : zz (I :: v) < zz (O :: w) ∨
          zz (I :: v) = zz (O :: w) ∧ (I :: v).length + 2 ≤ w.length := by
        cases w with
        | nil => cases h
        | cons a w =>
          rcases bit a with rfl | rfl
          · rw [zz_zero_zero]; left; omega
          · have e := h.b_one rfl
            subst w
            simp only [List.length_cons, zz_zero_one, zz_one] at *
            exact .inr ⟨trivial, Nat.le_refl _⟩
      obtain ⟨a, ha, sa⟩ := ih (I :: I :: v) (by
        simp only [zz_one, List.length_cons] at *; apply lex_step <;> intros <;> omega)
      refine ⟨a, ha, ?_⟩
      cases a <;> simp only [Size, pop, Bound, block, three, zz_one, zz_zero_one,
        List.length_cons] at * <;> first | trivial | constructor <;> omega

theorem scan_total (w : Word) : ∃ a, Scan w a ∧ Size w a := by
  suffices ∀ n k, ∀ w : Word, zz w = n → w.length = k → ∃ a, Scan w a ∧ Size w a from
    this _ _ w rfl rfl
  intro n
  induction n using Nat.strongRecOn with
  | _ n outer =>
    intro k
    induction k using Nat.strongRecOn with
    | _ k inner =>
      intro w hn hk
      have ih : ∀ x : Word, zz x < zz w ∨ zz x = zz w ∧ x.length < w.length →
          ∃ a, Scan x a ∧ Size x a := by
        rintro x (lt | ⟨e, lt⟩)
        · exact outer _ (hn ▸ lt) _ x rfl rfl
        · exact inner _ (hk ▸ lt) x (e.trans hn) rfl
      clear outer inner hn hk
      cases w with
      | nil => exact ⟨_, .nil, trivial⟩
      | cons x w =>
        rcases bit x with rfl | rfl
        · obtain ⟨a, ha, sa⟩ := ih w (by have := zz_le w; rw [List.length_cons]; apply lex_step <;> intros <;> omega)
          cases a with
          | done => exact ⟨_, .zeroDone ha, trivial⟩
          | d v =>
            refine ⟨_, .zeroD ha, ?_⟩
            have := zz_le w
            simp only [Size, Bound, three, zz_one, List.length_cons] at sa ⊢
            constructor <;> omega
          | b v =>
            obtain ⟨a, h, s⟩ := zeroB_call ha sa ih
            exact ⟨_, .zeroB ha h, s⟩
        · cases w with
          | nil => exact ⟨_, .last, by simp [Size, Bound, zz]⟩
          | cons y w =>
            rcases bit y with rfl | rfl
            · refine ⟨_, .turn w, ?_⟩
              have := zz_le w
              simp only [Size, Bound, zz_one, List.length_cons]
              constructor <;> omega
            · obtain ⟨_, h, s⟩ := ih w (by simp; omega)
              exact ⟨_, .pair h, s.pop⟩

theorem Scan.unique {w a b} (h : Scan w a) (g : Scan w b) : a = b := by
  induction h generalizing b with
  | nil | last | turn => cases g; rfl
  | pair _ ih =>
    cases g with
    | pair g => exact congrArg pop (ih g)
  | zeroDone _ ih =>
    cases g with
    | zeroDone => rfl
    | zeroD g | zeroB g _ => cases ih g
  | zeroD _ ih =>
    cases g with
    | zeroDone g | zeroB g _ => cases ih g
    | zeroD g => cases ih g; rfl
  | zeroB _ _ ih call =>
    cases g with
    | zeroDone g | zeroD g => cases ih g
    | zeroB g h => cases ih g; exact congrArg pop (call h)

theorem Scan.size {w a} (h : Scan w a) : Size w a := by
  obtain ⟨b, g, s⟩ := scan_total w
  exact h.unique g ▸ s

theorem Scan.b_bound {w v} (h : Scan w (.b v)) : Bound w v 0 := h.size
theorem Scan.d_bound {w v} (h : Scan w (.d v)) : Bound w v 2 := h.size

end Decidability.M4N2.Narrow.N34
