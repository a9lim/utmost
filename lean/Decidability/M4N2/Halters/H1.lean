import Utmost.Cell

/-!
# `---0LB_1LC1LB_1RD0RA_1LB0RC`: halting from every configuration

A hole of `(4, 2)` (`decidability/data/4x2-holes.tsv`, code 64,809,005) that halts from every
start (`decidability/targets/4x2-h1.md`; `4x2-halters.md`, H1).
`A`: 0 halts, 1 → 0LB. `B`: 0 → 1LC, 1 → 1LB. `C`: 0 → 1RD, 1 → 0RA. `D`: 0 → 1LB, 1 → 0RC.

**The C-macro** (`cm`). Every run passes through `C`, and from `C` at `p` the machine reads the
two cells `p, p+1`: `01` becomes `10` and `C` moves to `p+2`; `11` becomes `10` and `C` moves to
`p-1`; `10` halts; `00` becomes `11` and `B` walks left over 1s to the first 0, writes 1 there
and hands over to `C` one cell further left.

**Passes.** A *turn* `Turn J I` is `C` on the first cell of `I` with `1 0 1 0` just left of it
and `J` (read leftwards) beyond. From there the machine sweeps right, reading `I` as the
tokens `a = 01`, `b = 111`, `c = 0011` until a terminal (`000` and `10` halt, `110` and `0010`
turn), and marches back to the `1 0 1 0` without ever reading `J` (`sr`). What it leaves is
`body I = F(σ) G(term) X` for `I = σ term X`, with `F(a) = 11`, `F(b) = 110`, `F(c) = 0110`,
`G(110) = 1111`, `G(0010) = 01111`, and the unread rest `X` as it was. The march then reads
`J` cell by cell and turns at the first `0 0` it meets (`march`), which is again a turn,
`Turn J' (1 :: …)` with `J'` a proper suffix of `J` (`pass`).

**The argument.**

1. *Junk* (`turn_halts`): passes eat `J`, so after finitely many passes `J = []`.
2. *Clean passes* (`clean`): with `J = []` a pass takes `Turn [] (1 :: B)` to
   `Turn [] (1 :: body (1 :: B))`, and the pair `(zr .z B, |X|)` falls lexicographically
   unless the next pass halts (`mu_falls`). Here `zr` counts the `00` pairs and the 1-runs of
   odd length, and `X` is the unread rest of the parse. The proof runs the count on the old
   tape token by token and on the new one chunk by chunk (`Good`, `good`): the count of a
   token is never below the count of its image, and a finite product of the two counters
   with the new tape's parse is closed (`valid`, checked by `decide`).
3. *Startup* (`halts_C`): from any `C` the machine reaches a `00` step or halts, by induction
   on the right half-tape, and after a `00` step it is in a march state or at a turn.

So the machine halts from every configuration (`halts_all`), and the decider that always
answers `true` is correct.
-/

namespace Decidability.M4N2.Halters.H1

open Utmost

/-- Standard-format TM (4, 2): `---0LB_1LC1LB_1RD0RA_1LB0RC` -/
def machine : TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .halt
  | 0, 1 => .step ⟨0, by omega⟩ .L ⟨1, by omega⟩
  | 1, 0 => .step ⟨1, by omega⟩ .L ⟨2, by omega⟩
  | 1, 1 => .step ⟨1, by omega⟩ .L ⟨1, by omega⟩
  | 2, 0 => .step ⟨1, by omega⟩ .R ⟨3, by omega⟩
  | 2, 1 => .step ⟨0, by omega⟩ .R ⟨0, by omega⟩
  | 3, 0 => .step ⟨1, by omega⟩ .L ⟨1, by omega⟩
  | 3, 1 => .step ⟨0, by omega⟩ .R ⟨2, by omega⟩
  | _, _ => .halt

/-! ## Steps -/

abbrev Sym := Fin 2

/-- The head of a half-tape, blank beyond its end. -/
def hd0 (l : List Sym) : Sym := l.headD 0

theorem sym_cases (x : Sym) : x = 0 ∨ x = 1 := by
  revert x; decide

theorem step_A1 (l r : List Sym) :
    step machine (.running 0 ⟨l, 1, r⟩) = .running 1 ⟨l.tail, hd0 l, 0 :: r⟩ := by
  cases l <;> rfl

theorem step_B0 (l r : List Sym) :
    step machine (.running 1 ⟨l, 0, r⟩) = .running 2 ⟨l.tail, hd0 l, 1 :: r⟩ := by
  cases l <;> rfl

theorem step_B1 (l r : List Sym) :
    step machine (.running 1 ⟨l, 1, r⟩) = .running 1 ⟨l.tail, hd0 l, 1 :: r⟩ := by
  cases l <;> rfl

theorem step_C0 (l r : List Sym) :
    step machine (.running 2 ⟨l, 0, r⟩) = .running 3 ⟨1 :: l, hd0 r, r.tail⟩ := by
  cases r <;> rfl

theorem step_C1 (l r : List Sym) :
    step machine (.running 2 ⟨l, 1, r⟩) = .running 0 ⟨0 :: l, hd0 r, r.tail⟩ := by
  cases r <;> rfl

theorem step_D0 (l r : List Sym) :
    step machine (.running 3 ⟨l, 0, r⟩) = .running 1 ⟨l.tail, hd0 l, 1 :: r⟩ := by
  cases l <;> rfl

theorem step_D1 (l r : List Sym) :
    step machine (.running 3 ⟨l, 1, r⟩) = .running 2 ⟨0 :: l, hd0 r, r.tail⟩ := by
  cases r <;> rfl

/-- One step back: a configuration halts if its successor does. -/
theorem hs {q q' : Fin 4} {t t' : Tape 2} (hst : step machine (.running q t) = .running q' t')
    (h : HaltsFrom machine q' t') : HaltsFrom machine q t := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k + 1, ?_⟩
  show (run machine k (step machine (.running q t))).isHalted = true
  rw [hst]
  exact hk

theorem halts_A0 (l r : List Sym) : HaltsFrom machine 0 ⟨l, 0, r⟩ := ⟨1, rfl⟩

/-! ## The C-macro -/

/-- `B` on `h` with left half `l` and right half `r` walks left over 1s; the configuration of
    `C` it hands over to. -/
def walkB : Sym → List Sym → List Sym → Tape 2
  | h, [], r => if h = 1 then ⟨[], 0, 1 :: 1 :: r⟩ else ⟨[], 0, 1 :: r⟩
  | h, x :: l, r => if h = 1 then walkB x l (1 :: r) else ⟨l, x, 1 :: r⟩

theorem walkB_sound : ∀ (h : Sym) (l r : List Sym),
    HaltsFrom machine 2 (walkB h l r) → HaltsFrom machine 1 ⟨l, h, r⟩
  | h, [], r, H => by
    rcases sym_cases h with rfl | rfl
    · exact hs (step_B0 _ _) H
    · exact hs (step_B1 _ _) (hs (step_B0 _ _) H)
  | h, x :: l, r, H => by
    rcases sym_cases h with rfl | rfl
    · exact hs (step_B0 _ _) H
    · exact hs (step_B1 _ _) (walkB_sound x l (1 :: r) H)

/-- One macro step from `C`; `none` when the machine halts first. -/
def cm (t : Tape 2) : Option (Tape 2) :=
  if t.head = 0 then
    if hd0 t.right = 1 then some ⟨0 :: 1 :: t.left, hd0 t.right.tail, t.right.tail.tail⟩
    else some (walkB (hd0 t.left) t.left.tail (1 :: 1 :: t.right.tail))
  else
    if hd0 t.right = 1 then some ⟨t.left.tail, hd0 t.left, 1 :: 0 :: t.right.tail⟩
    else none

/-- `C` halts from where a macro step leads (trivially after a halt). -/
def CH : Option (Tape 2) → Prop
  | none => True
  | some t => HaltsFrom machine 2 t

theorem cm_sound (t : Tape 2) (H : CH (cm t)) : HaltsFrom machine 2 t := by
  obtain ⟨l, s, r⟩ := t
  rcases sym_cases s with rfl | rfl
  · refine hs (step_C0 _ _) ?_
    by_cases h1 : hd0 r = 1
    · rw [h1]
      refine hs (step_D1 _ _) ?_
      simp only [cm, if_pos h1, CH] at H
      exact H
    · have h0 : hd0 r = 0 := (sym_cases _).resolve_right h1
      rw [h0]
      refine hs (step_D0 _ _) (hs (step_B1 _ _) ?_)
      simp only [cm, h1, CH, if_true, if_false] at H
      exact walkB_sound _ _ _ H
  · refine hs (step_C1 _ _) ?_
    by_cases h1 : hd0 r = 1
    · rw [h1]
      refine hs (step_A1 _ _) (hs (step_B0 _ _) ?_)
      simp only [cm, h1, CH, if_true] at H
      exact H
    · have h0 : hd0 r = 0 := (sym_cases _).resolve_right h1
      rw [h0]
      exact halts_A0 _ _

/-- `n` macro steps. -/
def cmN : Nat → Tape 2 → Option (Tape 2)
  | 0, t => some t
  | n + 1, t => match cm t with
    | none => none
    | some t' => cmN n t'

theorem cmN_sound : ∀ (n : Nat) (t : Tape 2), CH (cmN n t) → HaltsFrom machine 2 t
  | 0, t, H => H
  | n + 1, t, H => by
    apply cm_sound
    unfold cmN at H
    cases h : cm t with
    | none => trivial
    | some t' =>
      rw [h] at H
      exact cmN_sound n t' H

theorem reach {n : Nat} {t t' : Tape 2} (h : cmN n t = some t') (H : HaltsFrom machine 2 t') :
    HaltsFrom machine 2 t :=
  cmN_sound n t (by rw [h]; exact H)

theorem halt_of {n : Nat} {t : Tape 2} (h : cmN n t = none) : HaltsFrom machine 2 t :=
  cmN_sound n t (by rw [h]; trivial)

/-! ## The sweep and the return -/

/-- `C` at the start of `I` with the sweep's window `0 1 0` just left of it and `L` beyond. -/
def S0 (L I : List Sym) : Tape 2 := ⟨0 :: 1 :: 0 :: L, hd0 I, I.tail⟩

/-- What a sweep from `S0 _ I` and the march back leave right of the window: `F(σ) G(term) X`
    for `I = σ term X`; `none` when the sweep halts. -/
def body : List Sym → Option (List Sym)
  | 0 :: 1 :: w => (body w).map (fun b => 1 :: 1 :: b)
  | 0 :: 0 :: 1 :: 1 :: w => (body w).map (fun b => 0 :: 1 :: 1 :: 0 :: b)
  | 1 :: 1 :: 1 :: w => (body w).map (fun b => 1 :: 1 :: 0 :: b)
  | 0 :: 0 :: 1 :: 0 :: w => some (0 :: 1 :: 1 :: 1 :: 1 :: w)
  | [0, 0, 1] => some [0, 1, 1, 1, 1]
  | 1 :: 1 :: 0 :: w => some (1 :: 1 :: 1 :: 1 :: w)
  | [1, 1] => some [1, 1, 1, 1]
  | [] => none
  | [0] => none
  | [0, 0] => none
  | 0 :: 0 :: 0 :: _ => none
  | [1] => none
  | 1 :: 0 :: _ => none

/-- Every `body` starts `y 1`. -/
theorem body_shape : ∀ {w B : List Sym}, body w = some B → ∃ y B', B = y :: 1 :: B'
  | 0 :: 1 :: w, B, h => by
    cases hw : body w with
    | none => simp [body, hw] at h
    | some b => simp only [body, hw, Option.map_some, Option.some.injEq] at h; exact ⟨1, b, h.symm⟩
  | 0 :: 0 :: 1 :: 1 :: w, B, h => by
    cases hw : body w with
    | none => simp [body, hw] at h
    | some b =>
      simp only [body, hw, Option.map_some, Option.some.injEq] at h; exact ⟨0, 1 :: 0 :: b, h.symm⟩
  | 1 :: 1 :: 1 :: w, B, h => by
    cases hw : body w with
    | none => simp [body, hw] at h
    | some b =>
      simp only [body, hw, Option.map_some, Option.some.injEq] at h; exact ⟨1, 0 :: b, h.symm⟩
  | 0 :: 0 :: 1 :: 0 :: w, B, h => by
    simp only [body, Option.some.injEq] at h; exact ⟨0, 1 :: 1 :: 1 :: w, h.symm⟩
  | [0, 0, 1], B, h => by
    simp only [body, Option.some.injEq] at h; exact ⟨0, [1, 1, 1], h.symm⟩
  | 1 :: 1 :: 0 :: w, B, h => by
    simp only [body, Option.some.injEq] at h; exact ⟨1, 1 :: 1 :: w, h.symm⟩
  | [1, 1], B, h => by
    simp only [body, Option.some.injEq] at h; exact ⟨1, [1, 1], h.symm⟩
  | [], _, h => by simp [body] at h
  | [0], _, h => by simp [body] at h
  | [0, 0], _, h => by simp [body] at h
  | 0 :: 0 :: 0 :: _, _, h => by simp [body] at h
  | [1], _, h => by simp [body] at h
  | 1 :: 0 :: _, _, h => by simp [body] at h

/-- The march back over the sweep's output for one token, from the window `1 1 y 1`. -/
theorem back (P F : List Sym) (n : Nat)
    (h0 : ∀ L Y, cmN n ⟨P ++ L, 1, 1 :: 0 :: 1 :: Y⟩ = some ⟨L, 1, 1 :: (F ++ 0 :: 1 :: Y)⟩)
    (h1 : ∀ L Y, cmN n ⟨P ++ L, 1, 1 :: 1 :: 1 :: Y⟩ = some ⟨L, 1, 1 :: (F ++ 1 :: 1 :: Y)⟩)
    (L : List Sym) {w : List Sym} {B : List Sym} (hB : body w = some B)
    (H : HaltsFrom machine 2 ⟨L, 1, 1 :: (F ++ B)⟩) : HaltsFrom machine 2 ⟨P ++ L, 1, 1 :: B⟩ := by
  obtain ⟨y, B', rfl⟩ := body_shape hB
  rcases sym_cases y with rfl | rfl
  · exact reach (h0 L B') H
  · exact reach (h1 L B') H

/-- Sweep and return: from `S0 L I` the machine halts or reaches `C` on `1 1 (body I)` with `L`
    untouched to its left. -/
theorem sr : ∀ (I L : List Sym), (∀ B, body I = some B → HaltsFrom machine 2 ⟨L, 1, 1 :: B⟩) →
    HaltsFrom machine 2 (S0 L I)
  | 0 :: 1 :: w, L, H => by
    refine reach (n := 1) rfl (sr w (1 :: 0 :: L) fun B hB => ?_)
    exact back [1, 0] [1, 1] 4 (fun _ _ => rfl) (fun _ _ => rfl) L hB
      (H _ (by simp [body, hB]))
  | 0 :: 0 :: 1 :: 1 :: w, L, H => by
    refine reach (n := 7) rfl (sr w (1 :: 1 :: 0 :: 1 :: L) fun B hB => ?_)
    exact back [1, 1, 0, 1] [0, 1, 1, 0] 6 (fun _ _ => rfl) (fun _ _ => rfl) L hB
      (H _ (by simp [body, hB]))
  | 1 :: 1 :: 1 :: w, L, H => by
    refine reach (n := 3) rfl (sr w (1 :: 1 :: 0 :: L) fun B hB => ?_)
    exact back [1, 1, 0] [1, 1, 0] 5 (fun _ _ => rfl) (fun _ _ => rfl) L hB
      (H _ (by simp [body, hB]))
  | 0 :: 0 :: 1 :: 0 :: w, L, H => reach (n := 12) rfl (H _ rfl)
  | [0, 0, 1], L, H => reach (n := 12) rfl (H _ rfl)
  | 1 :: 1 :: 0 :: w, L, H => reach (n := 7) rfl (H _ rfl)
  | [1, 1], L, H => reach (n := 7) rfl (H _ rfl)
  | [], L, _ => halt_of (n := 5) rfl
  | [0], L, _ => halt_of (n := 5) rfl
  | [0, 0], L, _ => halt_of (n := 5) rfl
  | 0 :: 0 :: 0 :: _, L, _ => halt_of (n := 5) rfl
  | [1], L, _ => halt_of (n := 1) rfl
  | 1 :: 0 :: _, L, _ => halt_of (n := 1) rfl

/-! ## Marches and passes -/

/-- A march state: `C` reading `1 1`, with `0 e` (`b = false`, `Y = e :: _`) or `1 1`
    (`b = true`) after them and `J` to the left. -/
def mst : Bool → List Sym → List Sym → Tape 2
  | false, J, Y => ⟨J, 1, 1 :: 0 :: Y⟩
  | true, J, Y => ⟨J, 1, 1 :: 1 :: 1 :: Y⟩

/-- A turn: `C` on the first cell of `I` with `1 0 1 0` just left of it and `J` beyond. -/
def Turn (J I : List Sym) : Tape 2 := S0 (1 :: J) I

/-- The march over `J` (read leftwards) from a march state: the turn it reaches. It turns at
    the first `0 0`; a blank reads as `0`. -/
def march : Bool → List Sym → List Sym → List Sym × List Sym
  | false, [], Y => ([], 1 :: Y)
  | false, 1 :: J, Y => march false J (0 :: Y)
  | false, 0 :: J, Y => march true J Y
  | true, [], Y => ([], 1 :: Y)
  | true, 1 :: J, Y => march false J (1 :: 1 :: Y)
  | true, 0 :: J, Y => (J, 1 :: Y)

theorem march_sound : ∀ (b : Bool) (J Y : List Sym),
    HaltsFrom machine 2 (Turn (march b J Y).1 (march b J Y).2) → HaltsFrom machine 2 (mst b J Y)
  | false, [], _, H => reach (n := 6) rfl H
  | false, 1 :: J, Y, H => reach (n := 1) rfl (march_sound false J (0 :: Y) H)
  | false, 0 :: J, Y, H => reach (n := 3) rfl (march_sound true J Y H)
  | true, [], _, H => reach (n := 3) rfl H
  | true, 1 :: J, Y, H => reach (n := 1) rfl (march_sound false J (1 :: 1 :: Y) H)
  | true, 0 :: _, _, H => reach (n := 3) rfl H

/-- The march eats `J`: what is left is empty or shorter. -/
theorem march_len : ∀ (b : Bool) (J Y : List Sym),
    (march b J Y).1 = [] ∨ (march b J Y).1.length < J.length
  | false, [], _ => Or.inl rfl
  | false, 1 :: J, Y => by
    rcases march_len false J (0 :: Y) with h | h
    · exact Or.inl h
    · exact Or.inr (by simp only [march, List.length_cons]; omega)
  | false, 0 :: J, Y => by
    rcases march_len true J Y with h | h
    · exact Or.inl h
    · exact Or.inr (by simp only [march, List.length_cons]; omega)
  | true, [], _ => Or.inl rfl
  | true, 1 :: J, Y => by
    rcases march_len false J (1 :: 1 :: Y) with h | h
    · exact Or.inl h
    · exact Or.inr (by simp only [march, List.length_cons]; omega)
  | true, 0 :: J, _ => Or.inr (by simp [march])

/-- A pass: from a turn, sweep and return, then march over `J`. -/
theorem pass (J I : List Sym)
    (H : ∀ B, body I = some B → HaltsFrom machine 2 (Turn (march false J B).1 (march false J B).2)) :
    HaltsFrom machine 2 (Turn J I) :=
  sr I (1 :: J) fun B hB => reach (n := 1) rfl (march_sound false J B (H B hB))

/-- Turns halt, given that clean turns `Turn [] (1 :: B)` do. -/
theorem turn_halts (clean : ∀ B, HaltsFrom machine 2 (Turn [] (1 :: B))) :
    ∀ J I, HaltsFrom machine 2 (Turn J I) := by
  have clean' : ∀ I, HaltsFrom machine 2 (Turn [] I) := fun I => pass [] I fun B _ => clean B
  suffices ∀ n J I, J.length = n → HaltsFrom machine 2 (Turn J I) from fun J I => this _ J I rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro J I hJ
    refine pass J I fun B _ => ?_
    rcases march_len false J B with h | h
    · rw [h]; exact clean' _
    · exact ih _ (hJ ▸ h) _ _ rfl

end Decidability.M4N2.Halters.H1
