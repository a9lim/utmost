import Decidability.M4N2.Counters.T10.Scan

/-!
# Deciding T10 at a wall

Remove any number k of 000 digits from the word before taking its
length. Ties are settled by the first three bits. A full carry
through k positive digits on input beginning with 1 always creates
at least one new zero digit when it returns. After removing that
digit the only tie left by the prefix test is the 101 counter.
-/

namespace Decidability.M4N2.Counters.T10

open Utmost

def tie : Word → Nat
  | 0 :: 1 :: _ => 1
  | 1 :: 0 :: 1 :: _ => 3
  | 1 :: _ => 2
  | _ => 0

def rank (w : Word) := 4 * w.length + tie w

theorem tieBound (w) : tie w < 4 := by unfold tie; split <;> decide

theorem short {x w : Word} (h : x.length < w.length) : rank x < rank w := by
  have := tieBound x
  unfold rank
  omega

theorem tieBreak {x w : Word} (h : x.length ≤ w.length) (g : tie x < tie w) :
    rank x < rank w := by unfold rank; omega

theorem digitDrop {w x} (h : Q w x) : rank (O :: x) < rank (D w) := by
  rcases Nat.lt_or_eq_of_le h.bound with p | p
  · exact short (Nat.succ_lt_succ p)
  obtain ⟨v,rfl⟩ := h.grows p
  exact tieBreak (Nat.succ_le_succ (Nat.le_of_eq p)) (show 0 < 1 by decide)

theorem oneDrop {w x} (h : Q (I :: w) x) :
    I :: w = [I,O,I] ∨ ∃ v, x = P v ∧ rank v < rank (I :: w) := by
  cases h with
  | top => exact .inl rfl
  | @climb w x q =>
    have p := q.bound
    obtain ⟨z,rfl⟩ := q.starts
    exact .inr ⟨_, rfl, tieBreak p (show 0 < 2 by decide)⟩
  | @fork w x q =>
    refine .inr ⟨_,rfl,?_⟩
    rcases Nat.lt_or_eq_of_le q.bound with p | p
    · exact short (Nat.succ_lt_succ (Nat.succ_lt_succ p))
    obtain ⟨v,rfl⟩ := q.grows p
    exact tieBreak (Nat.add_le_add_right (Nat.le_of_eq p) 2) (show 2 < 3 by decide)

def AllPads (w) := ∀ k l, Settles (W (pad k w) l)

theorem empty : AllPads [] := by
  intro k l
  cases k with
  | zero => exact Rank.reaches_of_reaches (tickLast _) (padClock 0 [O,I] _ rfl)
  | succ k => exact Rank.reaches_of_reaches (carry k retNil l) (padClock _ [O,I] _ rfl)

theorem zero : AllPads [O] := by
  intro k l
  cases k with
  | zero => exact Rank.reaches_of_reaches (tickLast _) (padClock 0 [O,I] _ rfl)
  | succ k => exact Rank.reaches_of_reaches (carry k retZero l) (padClock _ [O,I] _ rfl)

theorem pairReach (k w l) :
    Reaches machine (W (pad k (P w)) l) (W (pad k (U w)) l) := by
  cases k with
  | zero => exact tick _ _
  | succ k => exact carry k (retPair w) l

theorem badBit (w) : AllPads (O :: J w) := by
  intro k l
  cases k with
  | zero => exact halt _ _
  | succ k =>
    obtain ⟨t,h⟩ := enter k (O :: J w) l
    exact Rank.reaches_of_reaches h (halt _ _)

theorem digitWall {w} (s : Scan w)
    (ih : ∀ v, rank v < rank (D w) → AllPads v) : AllPads (D w) := by
  intro k l
  rcases s with g | ⟨x,g⟩
  · cases k with
    | zero => exact Rank.reaches_of_reaches (read w (J l)) (g (P (J l)))
    | succ k =>
      obtain ⟨t,h⟩ := enter k (D w) l
      exact Rank.reaches_of_reaches (h.trans (read w (O :: t))) (g (Z t))
  have p := ih _ (digitDrop g) (k+1) l
  apply Rank.reaches_of_reaches _ p
  cases k with
  | zero => exact fromOne g.ret l
  | succ k =>
    rw [← padZ (k+1)]
    exact carry k (retD g.ret) l

theorem oneWall {w} (s : Scan (I :: w))
    (ih : ∀ v, rank v < rank (I :: w) → AllPads v) : AllPads (I :: w) := by
  intro k l
  cases k with
  | zero =>
    exact Rank.reaches_of_reaches (skip w (J l)) (ih w (short (Nat.lt_succ_self _)) 0 (I :: l))
  | succ k =>
    rcases s with g | ⟨x,g⟩
    · obtain ⟨t,h⟩ := enter k (I :: w) l
      exact Rank.reaches_of_reaches h (g t)
    rcases oneDrop g with e | ⟨v, rfl, p⟩
    · rw [e]
      exact padClock _ _ _ rfl
    have r := ih v p (k+2) l
    rw [← padZ (k+1)] at r
    exact Rank.reaches_of_reaches (carry k g.ret l) r

theorem inductiveStep (w) (ih : ∀ v, rank v < rank w → AllPads v) : AllPads w := by
  have prev : Before w.length := fun v h l => ih v (short h) 0 l
  match w with
  | [] => exact empty
  | i :: w =>
    rcases bit i with rfl | rfl
    · match w with
      | [] => exact zero
      | j :: w =>
        rcases bit j with rfl | rfl
        · match w with
          | [] => exact fun k l =>
              Rank.reaches_of_reaches (pairReach k [] l) (padClock _ [O,I] _ rfl)
          | a :: w =>
            rcases bit a with rfl | rfl
            · intro k l
              rw [padZ]
              exact ih w (short (Nat.lt_add_of_pos_right (by decide : 0 < 3))) _ _
            exact fun k l => Rank.reaches_of_reaches (pairReach k (I :: w) l) (badBit _ _ _)
        match w with
        | [] => exact fun k l => padClock _ _ _ rfl
        | a :: w =>
          rcases bit a with rfl | rfl
          · exact digitWall (scan w (prev.lower (Nat.le_add_right _ 3))) ih
          exact badBit _
    exact oneWall (scan _ prev) ih

theorem wallN (n) (w) (h : rank w < n) : AllPads w := by
  induction n generalizing w with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ n ih => exact inductiveStep w (fun v g => ih v (by omega))

theorem wall (w l) : Settles (W w l) := wallN _ w (Nat.lt_succ_self _) 0 l

end Decidability.M4N2.Counters.T10
