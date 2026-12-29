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
3. *Startup* (`halts_C`): from any `C` the machine halts or reaches a `00` step or a march
   state, by induction on the right half-tape, and after a `00` step it is in a march state
   or at a turn (`post`, `walk`).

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

/-- A march state: `C` on `1 1`, then `0` (`b = false`) or `1 1` (`b = true`), then `Y`, with
    `J` to the left. -/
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


/-! ## The measure on clean passes -/

/-- The unread rest `X` of the sweep's parse of `I = σ term X` (anything when it halts). -/
def xr : List Sym → List Sym
  | 0 :: 1 :: w => xr w
  | 0 :: 0 :: 1 :: 1 :: w => xr w
  | 1 :: 1 :: 1 :: w => xr w
  | 0 :: 0 :: 1 :: 0 :: w => w
  | 1 :: 1 :: 0 :: w => w
  | _ => []

/-- The parse reads at least one cell. -/
theorem xr_lt : ∀ {w bw : List Sym}, body w = some bw → (xr w).length < w.length
  | 0 :: 1 :: w, _, h => by
    cases hw : body w with
    | none => simp [body, hw] at h
    | some _ => have := xr_lt hw; simp only [xr, List.length_cons]; omega
  | 0 :: 0 :: 1 :: 1 :: w, _, h => by
    cases hw : body w with
    | none => simp [body, hw] at h
    | some _ => have := xr_lt hw; simp only [xr, List.length_cons]; omega
  | 1 :: 1 :: 1 :: w, _, h => by
    cases hw : body w with
    | none => simp [body, hw] at h
    | some _ => have := xr_lt hw; simp only [xr, List.length_cons]; omega
  | 0 :: 0 :: 1 :: 0 :: w, _, _ => by simp only [xr, List.length_cons]; omega
  | [0, 0, 1], _, _ => by simp [xr]
  | 1 :: 1 :: 0 :: w, _, _ => by simp only [xr, List.length_cons]; omega
  | [1, 1], _, _ => by simp [xr]
  | [], _, h => by simp [body] at h
  | [0], _, h => by simp [body] at h
  | [0, 0], _, h => by simp [body] at h
  | 0 :: 0 :: 0 :: _, _, h => by simp [body] at h
  | [1], _, h => by simp [body] at h
  | 1 :: 0 :: _, _, h => by simp [body] at h

/-- The counter's states: the last cell read is `0`, or it is inside a run of 1s of even or of
    odd length so far. -/
inductive ZS | z | e | o
  deriving DecidableEq

/-- One cell: a `00` pair counts when its second `0` is read, an odd run of 1s when it closes. -/
def zstep : ZS → Sym → ZS × Nat
  | .z, 0 => (.z, 1)
  | .e, 0 => (.z, 0)
  | .o, 0 => (.z, 1)
  | .z, 1 => (.o, 0)
  | .e, 1 => (.o, 0)
  | .o, 1 => (.e, 0)

/-- The counter over a word: its final state and the count so far. -/
def zc : ZS → List Sym → ZS × Nat
  | q, [] => (q, 0)
  | q, x :: w => ((zc (zstep q x).1 w).1, (zstep q x).2 + (zc (zstep q x).1 w).2)

/-- A run still open at the end of the tape. -/
def endc : ZS → Nat
  | .o => 1
  | _ => 0

/-- `00` pairs plus odd runs of 1s, from state `q`. -/
def zr (q : ZS) (w : List Sym) : Nat := (zc q w).2 + endc (zc q w).1

theorem zc_append : ∀ (q : ZS) (u w : List Sym),
    zc q (u ++ w) = ((zc (zc q u).1 w).1, (zc q u).2 + (zc (zc q u).1 w).2)
  | q, [], w => by simp [zc]
  | q, x :: u, w => by
    simp only [List.cons_append, zc, zc_append (zstep q x).1 u w, Nat.add_assoc]

theorem zr_append (q : ZS) (u w : List Sym) : zr q (u ++ w) = (zc q u).2 + zr (zc q u).1 w := by
  simp only [zr, zc_append]; omega

theorem zr_cons (q : ZS) (x : Sym) (w : List Sym) :
    zr q (x :: w) = (zstep q x).2 + zr (zstep q x).1 w := by
  simp only [zr, zc]; omega

theorem zr_e_le (X : List Sym) : zr .e X ≤ zr .z X := by
  cases X with
  | nil => decide
  | cons x X =>
    rcases sym_cases x with rfl | rfl <;> simp only [zr_cons, zstep] <;> omega

theorem zr_e_lt (X : List Sym) : zr .e (0 :: X) < zr .z (0 :: X) := by
  simp only [zr_cons, zstep]; omega

theorem zr_e_one (X : List Sym) : zr .e (1 :: X) = zr .z (1 :: X) := by
  simp only [zr_cons, zstep]

/-- The sweep's tokens, with their cells and their images `F`. -/
inductive Tok | a | b | c
  deriving DecidableEq

def Tok.cells : Tok → List Sym
  | .a => [0, 1]
  | .b => [1, 1, 1]
  | .c => [0, 0, 1, 1]

def Tok.img : Tok → List Sym
  | .a => [1, 1]
  | .b => [1, 1, 0]
  | .c => [0, 1, 1, 0]

/-- Where the parse of the new tape stands after the images of some tokens: the cells it holds
    over (`0`, `1`, none, `1 1`), or halted, or turned. -/
inductive Lo | l0 | l1 | le | l11 | lh | lt
  deriving DecidableEq

def Lo.cells : Lo → List Sym
  | .l0 => [0]
  | .l1 => [1]
  | .l11 => [1, 1]
  | _ => []

/-- The parse of the new tape across one image. -/
def ptr : Lo → Tok → Lo
  | .l0, .a => .l1
  | .l0, .b => .lh
  | .l0, .c => .l0
  | .l1, .a => .le
  | .l1, .b => .l0
  | .l1, .c => .lh
  | .le, .a => .l11
  | .le, .b => .lt
  | .le, .c => .lh
  | .l11, .a => .l1
  | .l11, .b => .lh
  | .l11, .c => .lt
  | .lh, _ => .lh
  | .lt, _ => .lt

theorem ptr_spec : ∀ (lo : Lo) (t : Tok) (r : List Sym), lo ≠ .lh → lo ≠ .lt →
    (ptr lo t = .lh → body (lo.cells ++ (t.img ++ r)) = none) ∧
    (ptr lo t ≠ .lh → ptr lo t ≠ .lt →
      (body (lo.cells ++ (t.img ++ r)) = none ↔ body ((ptr lo t).cells ++ r) = none) ∧
      xr (lo.cells ++ (t.img ++ r)) = xr ((ptr lo t).cells ++ r)) := by
  intro lo t r h1 h2
  cases lo <;> cases t <;> simp_all [ptr, Lo.cells, Tok.img, body, xr]

/-- A state of the comparison: the counter on the old tape, the counter on the new one, the new
    tape's parse, and whether the old count has already pulled ahead. -/
structure St where
  q : ZS
  q' : ZS
  lo : Lo
  fl : Bool
  deriving DecidableEq

def fv (b : Bool) : Nat := if b then 1 else 0

@[simp] theorem fv_false : fv false = 0 := rfl

/-- One token on the old tape against its image on the new one. -/
def dst (s : St) (t : Tok) : St :=
  ⟨(zc s.q t.cells).1, (zc s.q' t.img).1, ptr s.lo t,
    s.fl || decide ((zc s.q' t.img).2 < (zc s.q t.cells).2)⟩

/-- The states that occur, starting from `⟨.e, .z, .l0, false⟩`. -/
def valid : List St :=
  [⟨.e, .z, .l0, false⟩, ⟨.e, .z, .l0, true⟩, ⟨.e, .z, .lh, false⟩, ⟨.e, .z, .lh, true⟩,
   ⟨.e, .z, .lt, true⟩, ⟨.o, .e, .le, true⟩, ⟨.o, .e, .l1, false⟩, ⟨.o, .e, .l1, true⟩,
   ⟨.o, .e, .l11, true⟩, ⟨.o, .e, .lh, false⟩, ⟨.o, .e, .lh, true⟩, ⟨.o, .e, .lt, true⟩,
   ⟨.o, .z, .lh, false⟩, ⟨.o, .z, .lh, true⟩, ⟨.o, .z, .lt, true⟩]

/-- `valid` is closed under tokens, and a token never counts less than its image. -/
theorem tok_check : ∀ s ∈ valid, ∀ t ∈ [Tok.a, .b, .c], dst s t ∈ valid ∧
    (zc s.q' t.img).2 + fv (dst s t).fl ≤ fv s.fl + (zc s.q t.cells).2 := by
  decide

theorem tok_ok {s : St} (hs : s ∈ valid) (t : Tok) : dst s t ∈ valid ∧
    (zc s.q' t.img).2 + fv (dst s t).fl ≤ fv s.fl + (zc s.q t.cells).2 :=
  tok_check s hs t (by cases t <;> simp)

/-- The terminals: both counters end where they should, and the old count is ahead, except
    for `110` from the start state. -/
theorem term_check : ∀ s ∈ valid, s.lo ≠ .lh →
    (zc s.q [1, 1, 0]).1 = .z ∧ (zc s.q' [1, 1, 1, 1]).1 = .e ∧
    (s ≠ ⟨.e, .z, .l0, false⟩ → (zc s.q' [1, 1, 1, 1]).2 < fv s.fl + (zc s.q [1, 1, 0]).2) ∧
    (zc s.q [0, 0, 1, 0]).1 = .z ∧ (zc s.q' [0, 1, 1, 1, 1]).1 = .e ∧
    (zc s.q' [0, 1, 1, 1, 1]).2 < fv s.fl + (zc s.q [0, 0, 1, 0]).2 := by
  decide

/-- What a clean pass does to the measure, read from state `s` on the rest `w` of the old tape:
    the new tape's parse has halted, or will halt, or the count falls, or it ties and the
    unread rest gets shorter. -/
def Good (s : St) (w : List Sym) : Prop :=
  ∀ bw, body w = some bw →
    s.lo = .lh ∨
    (s.lo ≠ .lt ∧ body (s.lo.cells ++ bw) = none) ∨
    zr s.q' bw < fv s.fl + zr s.q w ∨
    (s.lo ≠ .lt ∧ zr s.q' bw = fv s.fl + zr s.q w ∧
      (xr (s.lo.cells ++ bw)).length < (xr w).length)

theorem good_tok (t : Tok) (w : List Sym) (s : St) (hs : s ∈ valid)
    (hb : body (t.cells ++ w) = (body w).map (t.img ++ ·)) (hx : xr (t.cells ++ w) = xr w)
    (ih : Good (dst s t) w) : Good s (t.cells ++ w) := by
  intro bw hbw
  rw [hb] at hbw
  cases hw : body w with
  | none => rw [hw] at hbw; simp at hbw
  | some bw' =>
    rw [hw] at hbw
    simp only [Option.map_some, Option.some.injEq] at hbw
    subst hbw
    have hc := (tok_ok hs t).2
    have e1 : zr s.q (t.cells ++ w) = (zc s.q t.cells).2 + zr (dst s t).q w := zr_append _ _ _
    have e2 : zr s.q' (t.img ++ bw') = (zc s.q' t.img).2 + zr (dst s t).q' bw' := zr_append _ _ _
    rw [e1, e2, hx]
    have hlo : (dst s t).lo = ptr s.lo t := rfl
    have IH := ih bw' hw
    by_cases hh : s.lo = .lh
    · exact Or.inl hh
    by_cases ht : s.lo = .lt
    · have h' : (dst s t).lo = .lt := by rw [hlo, ht]; rfl
      rcases IH with h | h | h | h
      · rw [h'] at h; cases h
      · exact absurd h' h.1
      · right; right; left; omega
      · exact absurd h' h.1
    obtain ⟨p1, p2⟩ := ptr_spec s.lo t bw' hh ht
    by_cases h1 : (dst s t).lo = .lh
    · exact Or.inr (Or.inl ⟨ht, p1 (hlo ▸ h1)⟩)
    by_cases h2 : (dst s t).lo = .lt
    · rcases IH with h | h | h | h
      · exact absurd h h1
      · exact absurd h2 h.1
      · right; right; left; omega
      · exact absurd h2 h.1
    obtain ⟨q1, q2⟩ := p2 (hlo ▸ h1) (hlo ▸ h2)
    rw [← hlo] at q1 q2
    rcases IH with h | h | h | h
    · exact absurd h h1
    · exact Or.inr (Or.inl ⟨ht, q1.2 h.2⟩)
    · right; right; left; omega
    · obtain ⟨_, h3, h4⟩ := h
      by_cases hlt : (zc s.q' t.img).2 + fv (dst s t).fl < fv s.fl + (zc s.q t.cells).2
      · right; right; left; omega
      · right; right; right
        refine ⟨ht, by omega, ?_⟩
        rw [q2]
        exact h4

theorem good_term (s : St) (tc g X : List Sym)
    (hb : body (tc ++ X) = some (g ++ X)) (hq : (zc s.q tc).1 = .z) (hq' : (zc s.q' g).1 = .e)
    (hk : (zc s.q' g).2 < fv s.fl + (zc s.q tc).2) : Good s (tc ++ X) := by
  intro bw hbw
  rw [hb, Option.some.injEq] at hbw
  subst hbw
  right; right; left
  rw [zr_append, zr_append, hq, hq']
  have := zr_e_le X
  omega

/-- The one tie at a terminal: `110` from the start state, where the next parse begins
    afresh on `X`. -/
theorem good_tie (X : List Sym) : Good ⟨.e, .z, .l0, false⟩ (1 :: 1 :: 0 :: X) := by
  intro bw hbw
  simp only [body, Option.some.injEq] at hbw
  subst hbw
  have e1 : zr .e (1 :: 1 :: 0 :: X) = zr .z X := by simp only [zr_cons, zstep, Nat.zero_add]
  have e2 : zr .z (1 :: 1 :: 1 :: 1 :: X) = zr .e X := by
    simp only [zr_cons, zstep, Nat.zero_add]
  simp only [e1, e2, fv_false, Lo.cells, Nat.zero_add]
  cases X with
  | nil => exact Or.inr (Or.inl ⟨by decide, rfl⟩)
  | cons x X =>
    rcases sym_cases x with rfl | rfl
    · exact Or.inr (Or.inr (Or.inl (zr_e_lt X)))
    · cases hX : body (1 :: X) with
      | none =>
        refine Or.inr (Or.inl ⟨by decide, ?_⟩)
        show ((body (1 :: X)).map _).map _ = none
        rw [hX]; rfl
      | some _ =>
        refine Or.inr (Or.inr (Or.inr ⟨by decide, zr_e_one X, ?_⟩))
        show (xr (1 :: X)).length < (xr (1 :: 1 :: 0 :: 1 :: X)).length
        exact xr_lt hX

theorem zr_001 (q : ZS) : zr q [0, 0, 1] = zr q [0, 0, 1, 0] := by cases q <;> decide

theorem zr_11 (q : ZS) : zr q [1, 1] = zr q [1, 1, 0] := by cases q <;> decide

theorem good_none {s : St} {w : List Sym} (h : body w = none) : Good s w := fun _ h' => by
  rw [h] at h'; cases h'

theorem good_0010 (w : List Sym) (s : St) (hs : s ∈ valid) : Good s (0 :: 0 :: 1 :: 0 :: w) := by
  by_cases hh : s.lo = .lh
  · exact fun _ _ => Or.inl hh
  have := term_check s hs hh
  exact good_term s [0, 0, 1, 0] [0, 1, 1, 1, 1] w rfl this.2.2.2.1 this.2.2.2.2.1
    this.2.2.2.2.2

theorem good_001 (s : St) (hs : s ∈ valid) : Good s [0, 0, 1] := by
  intro bw hbw
  rw [zr_001]
  exact good_0010 [] s hs bw hbw

theorem good_110 (w : List Sym) (s : St) (hs : s ∈ valid) : Good s (1 :: 1 :: 0 :: w) := by
  by_cases hh : s.lo = .lh
  · exact fun _ _ => Or.inl hh
  by_cases h0 : s = ⟨.e, .z, .l0, false⟩
  · subst h0; exact good_tie w
  have := term_check s hs hh
  exact good_term s [1, 1, 0] [1, 1, 1, 1] w rfl this.1 this.2.1 (this.2.2.1 h0)

theorem good_11 (s : St) (hs : s ∈ valid) : Good s [1, 1] := by
  intro bw hbw
  rw [zr_11]
  exact good_110 [] s hs bw hbw

theorem good : ∀ (w : List Sym) (s : St), s ∈ valid → Good s w
  | 0 :: 1 :: w, s, hs => good_tok .a w s hs rfl rfl (good w _ (tok_ok hs .a).1)
  | 0 :: 0 :: 1 :: 1 :: w, s, hs => good_tok .c w s hs rfl rfl (good w _ (tok_ok hs .c).1)
  | 1 :: 1 :: 1 :: w, s, hs => good_tok .b w s hs rfl rfl (good w _ (tok_ok hs .b).1)
  | 0 :: 0 :: 1 :: 0 :: w, s, hs => good_0010 w s hs
  | [0, 0, 1], s, hs => good_001 s hs
  | 1 :: 1 :: 0 :: w, s, hs => good_110 w s hs
  | [1, 1], s, hs => good_11 s hs
  | [], _, _ => good_none rfl
  | [0], _, _ => good_none rfl
  | [0, 0], _, _ => good_none rfl
  | 0 :: 0 :: 0 :: _, _, _ => good_none rfl
  | [1], _, _ => good_none rfl
  | 1 :: 0 :: _, _, _ => good_none rfl

/-- A clean pass from `Turn [] (1 :: B)` leads to `Turn [] (1 :: B')`: the next pass halts, or
    `(zr .z B, |X|)` falls. -/
theorem mu_falls (B B' : List Sym) (h1 : body (1 :: B) = some B') :
    body (1 :: B') = none ∨ zr .z B' < zr .z B ∨
      (zr .z B' = zr .z B ∧ (xr (1 :: B')).length < (xr (1 :: B)).length) := by
  match B, h1 with
  | 1 :: 1 :: w, h1 =>
    cases hw : body w with
    | none => simp [body, hw] at h1
    | some bw =>
      simp only [body, hw, Option.map_some, Option.some.injEq] at h1
      subst h1
      have e1 : zr .z (1 :: 1 :: w) = zr .e w := by simp only [zr_cons, zstep, Nat.zero_add]
      have e2 : zr .z (1 :: 1 :: 0 :: bw) = zr .z bw := by simp only [zr_cons, zstep, Nat.zero_add]
      rw [e1, e2]
      rcases good w ⟨.e, .z, .l0, false⟩ (by decide) bw hw with h | h | h | h
      · cases h
      · left
        have h2 : body (0 :: bw) = none := h.2
        show ((body (0 :: bw)).map _) = none
        rw [h2]; rfl
      · right; left; simpa using h
      · right; right
        simp only [fv_false, Nat.zero_add] at h
        exact ⟨h.2.1, h.2.2⟩
  | 1 :: 0 :: w, h1 =>
    simp only [body, Option.some.injEq] at h1
    subst h1
    right; left
    have e1 : zr .z (1 :: 0 :: w) = 1 + zr .z w := by simp only [zr_cons, zstep, Nat.zero_add]
    have e2 : zr .z (1 :: 1 :: 1 :: 1 :: w) = zr .e w := by simp only [zr_cons, zstep, Nat.zero_add]
    rw [e1, e2]
    have := zr_e_le w
    omega
  | [1], h1 =>
    simp only [body, Option.some.injEq] at h1
    subst h1
    right; left; decide
  | [], h1 => simp [body] at h1
  | 0 :: _, h1 => simp [body] at h1

/-- Clean turns halt. -/
theorem clean : ∀ B, HaltsFrom machine 2 (Turn [] (1 :: B)) := by
  suffices ∀ a b B, zr .z B = a → (xr (1 :: B)).length = b →
      HaltsFrom machine 2 (Turn [] (1 :: B)) from fun B => this _ _ B rfl rfl
  intro a
  induction a using Nat.strongRecOn with
  | ind a iha =>
  intro b
  induction b using Nat.strongRecOn with
  | ind b ihb =>
  intro B ha hb
  refine pass [] (1 :: B) fun B' hB' => ?_
  show HaltsFrom machine 2 (Turn [] (1 :: B'))
  rcases mu_falls B B' hB' with h | h | ⟨h1, h2⟩
  · exact sr _ _ fun B'' h'' => by rw [h] at h''; cases h''
  · exact iha _ (ha ▸ h) _ B' rfl rfl
  · exact ihb _ (hb ▸ h2) B' (h1.trans ha) rfl


/-! ## Startup and the decider -/

theorem turns (J I : List Sym) : HaltsFrom machine 2 (Turn J I) := turn_halts clean J I

theorem msts (b : Bool) (J Y : List Sym) : HaltsFrom machine 2 (mst b J Y) :=
  march_sound b J Y (turns _ _)

/-- Where a `00` step leaves `C`: three 1s to its right. -/
theorem post (l : List Sym) (h : Sym) (R : List Sym) : HaltsFrom machine 2 ⟨l, h, 1 :: 1 :: 1 :: R⟩ := by
  rcases sym_cases h with rfl | rfl
  · match R with
    | [] => exact reach (n := 4) rfl (msts true (1 :: l) [])
    | 0 :: R => exact reach (n := 4) rfl (msts true (1 :: l) R)
    | 1 :: R => exact reach (n := 4) rfl (turns (1 :: l) R)
  · exact msts true l R

theorem walk : ∀ (h : Sym) (l R : List Sym), HaltsFrom machine 2 (walkB h l (1 :: 1 :: R))
  | h, [], R => by
    rcases sym_cases h with rfl | rfl
    · exact post [] 0 R
    · exact post [] 0 (1 :: R)
  | h, x :: l, R => by
    rcases sym_cases h with rfl | rfl
    · exact post l x R
    · exact walk x l (1 :: R)

/-- `C` halts from every configuration. -/
theorem halts_C (t : Tape 2) : HaltsFrom machine 2 t := by
  obtain ⟨l, h, r⟩ := t
  suffices ∀ n (l : List Sym) h r, r.length = n → HaltsFrom machine 2 ⟨l, h, r⟩ from
    this _ l h r rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  intro l h r hr
  rcases sym_cases h with rfl | rfl
  · match r, hr with
    | [], _ => exact reach (n := 1) rfl (walk (hd0 l) l.tail [])
    | 0 :: r, _ => exact reach (n := 1) rfl (walk (hd0 l) l.tail r)
    | 1 :: r, hr =>
      have : r.tail.length < n := by
        rw [← hr, List.length_tail, List.length_cons]; omega
      exact reach (n := 1) rfl (ih _ this (0 :: 1 :: l) (hd0 r) r.tail rfl)
  · match r, hr, l with
    | [], _, _ => exact halt_of (n := 1) rfl
    | 0 :: _, _, _ => exact halt_of (n := 1) rfl
    | 1 :: r, hr, [] =>
      have : r.length < n := by rw [← hr, List.length_cons]; omega
      exact reach (n := 2) rfl (ih _ this _ _ r rfl)
    | 1 :: r, hr, 0 :: l =>
      have : r.length < n := by rw [← hr, List.length_cons]; omega
      exact reach (n := 2) rfl (ih _ this _ _ r rfl)
    | 1 :: r, _, 1 :: l => exact reach (n := 1) rfl (msts false l r)

theorem halts_B (t : Tape 2) : HaltsFrom machine 1 t := by
  obtain ⟨l, h, r⟩ := t
  exact walkB_sound h l r (halts_C _)

theorem halts_A (t : Tape 2) : HaltsFrom machine 0 t := by
  obtain ⟨l, h, r⟩ := t
  rcases sym_cases h with rfl | rfl
  · exact halts_A0 l r
  · exact hs (step_A1 l r) (halts_B _)

theorem halts_D (t : Tape 2) : HaltsFrom machine 3 t := by
  obtain ⟨l, h, r⟩ := t
  rcases sym_cases h with rfl | rfl
  · exact hs (step_D0 l r) (halts_B _)
  · exact hs (step_D1 l r) (halts_C _)

theorem halts_all (q : Fin 4) (t : Tape 2) : HaltsFrom machine q t := by
  have : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by revert q; decide
  rcases this with rfl | rfl | rfl | rfl
  · exact halts_A t
  · exact halts_B t
  · exact halts_C t
  · exact halts_D t

/-- The decider: `H1` halts from every configuration. -/
def decider : Fin 4 → Tape 2 → Bool := fun _ _ => true

/-- `---0LB_1LC1LB_1RD0RA_1LB0RC` halts from a configuration exactly when `decider` says so. -/
theorem decided_table : MachineDecidedBy machine decider :=
  fun q t => ⟨fun _ => halts_all q t, fun _ => rfl⟩

/-- `machine` is the table of code 64,809,005, the hole's code in
    `decidability/data/4x2-holes.tsv`. -/
theorem code_eq : machine.code = 64809005 := by decide +kernel

/-- The same theorem for the machine of the hole's code. -/
theorem decided : MachineDecidedBy (TM.ofCode 4 2 64809005) decider := by
  rw [← code_eq, TM.ofCode_code]
  exact decided_table

end Decidability.M4N2.Halters.H1
