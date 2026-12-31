import Decidability.M4N2.Counters.M4.Tape
import Decidability.M4N2.Counters.M4.Zone

/-!
# Visits to M4's left frontier

There are two iterations. The first takes an A return on Xᵢ(t) to
Xⱼ₊₁(y) and continues at (j,y). The second does the same for B
returns, with an extra 010 on the tape. In either iteration, an
output with no leading pairs or with at least three ends the chain.
-/

namespace Decidability.M4N2.Counters.M4

open Utmost Out

inductive Mode where
  | direct
  | extra
  deriving DecidableEq, Repr

open Mode

def Mode.out : Mode → Word → Out
  | direct => a
  | extra => b

abbrev Node := Nat × Word

/-- The successor is written first, for accessibility. -/
def Step (m : Mode) (z w : Node) : Prop :=
  w.1 < 2 ∧ z.1 < 2 ∧ Seq (X w.1 w.2) (m.out (X (z.1+1) z.2))

def Termination := ∀ m w, Acc (Step m) w

def Front (w : Word) := Settles (enter 1 [] (pair w))

variable {w x y : Word} {m : Mode} {r : Out}

theorem Front.of_stop (p : G w stop) : Front w :=
  Rank.reaches_of_reaches ⟨1, rfl⟩ (p.sound [I])

theorem Front.of_b (p : G w (b x)) : Front w :=
  Rank.reaches_of_reaches ⟨1, rfl⟩ (Rank.reaches_of_reaches (p.sound [I])
    (Rank.reaches_of_reaches ⟨1, rfl⟩ (escape (O :: pair x))))

theorem Front.prev (p : G w (a x)) (h : Front x) : Front w :=
  Rank.reaches_of_reaches ⟨1, rfl⟩ (Rank.reaches_of_reaches (p.sound [I])
    (Rank.reaches_of_reaches ⟨1, rfl⟩ h))

/-- The remaining alternatives to 010 are 001, 000 and 10. -/
theorem v_front (w) (h : ∀ x y, G w (a x) → G x (b y) → Front (V y))
    (p : ∀ t, Front (U t)) : Front (V w) := by
  obtain ⟨r, g⟩ := scans (pair w)
  cases r with
  | stop => exact Front.of_stop (.cut g)
  | b => exact Front.prev (.rb g) (glider _)
  | a x =>
    obtain ⟨s, q⟩ := scans (pair x)
    cases s with
    | stop => exact Front.of_stop (.mid g q)
    | b => exact Front.prev (.ab g q) (h _ _ g q)
    | a y =>
      obtain ⟨u, t⟩ := scans (pair y)
      cases u with
      | stop => exact Front.of_stop (.aa g q t)
      | a => exact Front.of_b (.aa g q t)
      | b => exact Front.prev (.aa g q t) (Front.prev (paired _) (p _))

def Visit : Mode → Nat → Word → Prop
  | direct, n, t => Front (X n t)
  | extra, n, t => Front (V (X n t))

theorem x_step (n t) : ∃ x, G (X n t) (a x) := by
  cases n with
  | zero => exact ⟨_, plain _⟩
  | succ => exact ⟨_, paired _⟩

theorem done (m t) : Visit m 0 t := by
  cases m with
  | direct => exact glider _
  | extra => exact Front.of_b (.aa (plain _) (plain _) (plain _))

theorem visit_step {n t} (p : Seq (X n t) r) (s : Block r)
    (ih : ∀ j y, r = m.out (X (j+1) y) → Visit m (j+1) y) :
    Visit m (n+1) t := by
  cases m with
  | direct =>
    apply Front.prev (paired _)
    cases r with
    | stop => exact Front.of_stop p.scan
    | b => exact Front.of_b p.scan
    | a =>
      obtain ⟨k, y, rfl⟩ := s
      apply Front.prev p.scan
      cases k with
      | zero => exact done direct y
      | succ => exact ih _ _ rfl
  | extra =>
    cases r with
    | stop => exact Front.of_stop (.mid (paired _) p.scan)
    | a =>
      obtain ⟨k, y, rfl⟩ := s
      obtain ⟨_, q⟩ := x_step k y
      exact Front.of_b (.aa (paired _) p.scan q)
    | b =>
      obtain ⟨k, y, rfl⟩ := s
      apply Front.prev (.ab (paired _) p.scan)
      cases k with
      | zero => exact done extra y
      | succ => exact ih _ _ rfl

theorem last_visit {n} (hn : 2 ≤ n) (m t) : Visit m (n+1) t := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 2 k]
  obtain ⟨y, p⟩ := large k t
  apply visit_step p p.block
  intro j z e
  cases m <;> cases e

theorem visits (h : Termination) (m n t) : Visit m n t := by
  suffices ∀ z : Node, Acc (Step m) z → Visit m (z.1+1) z.2 by
    cases n with
    | zero => exact done m t
    | succ k => exact this (k,t) (h _ _)
  intro z a
  induction a with
  | intro z _ ih =>
    match Nat.lt_or_ge z.1 2 with
    | .inr p => exact last_visit p m _
    | .inl p =>
      obtain ⟨r, q⟩ := seqs (X z.1 z.2)
      apply visit_step q q.block
      intro j y e
      match Nat.lt_or_ge j 2 with
      | .inr s => exact last_visit s m _
      | .inl s => exact ih (j,y) ⟨p, s, e ▸ q⟩


theorem u_front (h : Termination) (w) : Front (U w) := by
  obtain ⟨r, p⟩ := seqs w
  cases r with
  | stop => exact Front.of_stop p.scan
  | b => exact Front.of_b p.scan
  | a =>
    obtain ⟨n, t, rfl⟩ := p.block
    exact Front.prev p.scan (visits h direct n t)

theorem v_all (h : Termination) (w) : Front (V w) := by
  apply v_front w _ (u_front h)
  intro x y g q
  apply v_front y _ (u_front h)
  intro u v d e
  obtain ⟨n, t, rfl⟩ := ((after g q).next d).scan e
  exact visits h extra n t

theorem front00 (h : Termination) (w) : Front (O :: O :: w) := by
  match w with
  | [] => exact Front.of_stop (.cut .zero)
  | i :: w =>
    rcases bit i with rfl | rfl
    · exact u_front h w
    · exact glider _

theorem frontier (h : Termination) (w) : Front w := by
  match w with
  | [] => exact Front.of_stop .empty
  | i :: w =>
    rcases bit i with rfl | rfl
    · match w with
      | [] => exact Front.of_stop (.cut .nil)
      | i :: w =>
        rcases bit i with rfl | rfl
        · exact front00 h w
        · match w with
          | [] => exact Front.of_stop (.cut .one)
          | i :: w =>
            rcases bit i with rfl | rfl
            · exact v_all h w
            · exact Front.of_stop (.cut .ii)
    · exact Front.prev .i (front00 h w)

end Decidability.M4N2.Counters.M4
