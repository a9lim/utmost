import Utmost.Sweep
import Universality.M8N3.Program

/-!
# The (8, 3) machine, command by command

The machine, its symbols, and what it does with one command. The tape is

    _   1 0 … 1    0 0 … 0    _    0 1 … 1   _
        register   consumed   sep  queue

and the machine rests in state `L0` on the cell left of the separator
(`Rest`). The queue is Grill Tag's with one more `0` at its end, a Grill Tag
`1` written as tape `0` and a Grill Tag `0` as tape `1`; its first cell is
the current cell. From rest the machine makes one round trip:

- **Register** (`ask`). `L0` and `L1` carry the running XOR to the left, so
  each cell of the register becomes the XOR of itself and the cells to its
  right, and the state at the blank left of it is the XOR of all of them.
  The consumed cells are tape zeros and change nothing. Read from the
  separator leftward the register is a list under prefix XOR, so by
  `M2N14.enc_step`, for the register of the string `a :: s`, the state is
  `L_a` and the register left behind is that of `s ++ [a]`. `L_a` turns into
  `R_a`, which walks back to the separator.
- **Trip.** What happens right of the separator, which does not depend on
  what is left of it:

      R0, current cell a 0   turn back at the cell                 trip_0_closed
      R0, current cell a 1   cross the queue, append the pair 1 0   trip_0_open
      R1, current cell a 0   the separator becomes a consumed
                             cell, the current cell the separator   trip_1_closed
      R1, current cell a 1   the same, and cross the queue and
                             append a 0                             trip_1_open
      R1, no next cell       halt                                   trip_1_halt

`cmd_0_closed` … `cmd_1_open` are a command each, from rest to rest in at
least one step, and `block_closed`, `block_open`, `block_halt` are the
commands of a whole run, `m` times `false` and a `true`, read off the front
of the register's string and left at its back.
-/

namespace Utmost

namespace M8N3

open List (replicate)
open M2N14 (enc pxorAux outAux enc_step)

/-- Standard-format TM (8, 3): `0RC1LA2LB_0RD2LB1LA_0RE1RC2RC_1RF1RD2RD_---1RD2LH_2LH0RG0RH_2LH1RG2RG_0LA1LH2LH` -/
def machine : Utmost.TM 8 3 where
  trans q s := match q.val, s.val with
  | 0, 0 => .step ⟨0, by omega⟩ .R ⟨2, by omega⟩
  | 0, 1 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | 0, 2 => .step ⟨2, by omega⟩ .L ⟨1, by omega⟩
  | 1, 0 => .step ⟨0, by omega⟩ .R ⟨3, by omega⟩
  | 1, 1 => .step ⟨2, by omega⟩ .L ⟨1, by omega⟩
  | 1, 2 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | 2, 0 => .step ⟨0, by omega⟩ .R ⟨4, by omega⟩
  | 2, 1 => .step ⟨1, by omega⟩ .R ⟨2, by omega⟩
  | 2, 2 => .step ⟨2, by omega⟩ .R ⟨2, by omega⟩
  | 3, 0 => .step ⟨1, by omega⟩ .R ⟨5, by omega⟩
  | 3, 1 => .step ⟨1, by omega⟩ .R ⟨3, by omega⟩
  | 3, 2 => .step ⟨2, by omega⟩ .R ⟨3, by omega⟩
  | 4, 0 => .halt
  | 4, 1 => .step ⟨1, by omega⟩ .R ⟨3, by omega⟩
  | 4, 2 => .step ⟨2, by omega⟩ .L ⟨7, by omega⟩
  | 5, 0 => .step ⟨2, by omega⟩ .L ⟨7, by omega⟩
  | 5, 1 => .step ⟨0, by omega⟩ .R ⟨6, by omega⟩
  | 5, 2 => .step ⟨0, by omega⟩ .R ⟨7, by omega⟩
  | 6, 0 => .step ⟨2, by omega⟩ .L ⟨7, by omega⟩
  | 6, 1 => .step ⟨1, by omega⟩ .R ⟨6, by omega⟩
  | 6, 2 => .step ⟨2, by omega⟩ .R ⟨6, by omega⟩
  | 7, 0 => .step ⟨0, by omega⟩ .L ⟨0, by omega⟩
  | 7, 1 => .step ⟨1, by omega⟩ .L ⟨7, by omega⟩
  | 7, 2 => .step ⟨2, by omega⟩ .L ⟨7, by omega⟩
  | _, _ => .halt

/-! ## Symbols and states

`_ 0 1`, in that order; states `L0 L1 R0 R1 E0 E1 A W`. -/

/-- `_`, the blank: the left end of the register, the separator, and the end
    of the queue. -/
abbrev BL : Fin 3 := 0
/-- Tape `0`: a `false` of the register, a consumed cell, a `true` of the
    queue. -/
abbrev T0 : Fin 3 := 1
/-- Tape `1`: a `true` of the register, a `false` of the queue. -/
abbrev T1 : Fin 3 := 2

/-- `L0`: the sweep to the left with XOR `false` so far; the start, and the
    state at rest. -/
abbrev qL0 : Fin 8 := 0
/-- `L1`: the sweep to the left with XOR `true` so far. -/
abbrev qL1 : Fin 8 := 1
/-- `R0`: back to the separator with the command `false`. -/
abbrev qR0 : Fin 8 := 2
/-- `R1`: back to the separator with the command `true`; also across the
    queue to append a pair. -/
abbrev qR1 : Fin 8 := 3
/-- `E0`: the command `false` at the current cell. -/
abbrev qE0 : Fin 8 := 4
/-- `E1`: the command `true` at the current cell; at the end of the queue,
    the second cell of a pair. -/
abbrev qE1 : Fin 8 := 5
/-- `A`: across the queue to append the late `0`. -/
abbrev qA : Fin 8 := 6
/-- `W`: the way back to the separator. -/
abbrev qW : Fin 8 := 7

/-- The sweeping state whose XOR so far is `c`. -/
def qL : Bool → Fin 8
  | false => qL0
  | true => qL1

/-- The returning state that carries the command `c`. -/
def qR : Bool → Fin 8
  | false => qR0
  | true => qR1

/-- A bit of the register. -/
def cB : Bool → Fin 3
  | false => T0
  | true => T1

/-- A bit of the queue: inverted. -/
def cq : Bool → Fin 3
  | false => T1
  | true => T0

/-! ## What each state writes -/

theorem write_qL0_T0 : machine.write qL0 T0 = T0 := rfl
theorem write_qR_T0 (a : Bool) : machine.write (qR a) T0 = T0 := by cases a <;> rfl
theorem write_qW_T0 : machine.write qW T0 = T0 := rfl
theorem write_qW_T1 : machine.write qW T1 = T1 := rfl
theorem cq_false : cq false = T1 := rfl
theorem cq_true : cq true = T0 := rfl

theorem map_map_of {f g : Bool → Fin 3} {h : Fin 3 → Fin 3} (hfg : ∀ b, h (f b) = g b)
    (w : List Bool) : (w.map f).map h = w.map g := by
  rw [List.map_map]
  exact List.map_congr_left fun b _ => hfg b

theorem map_wR_cB (a : Bool) (w : List Bool) :
    (w.map cB).map (machine.write (qR a)) = w.map cB :=
  map_map_of (fun b => by cases a <;> cases b <;> rfl) w

theorem map_wR1_cq (w : List Bool) : (w.map cq).map (machine.write qR1) = w.map cq :=
  map_map_of (fun b => by cases b <;> rfl) w

theorem map_wA_cq (w : List Bool) : (w.map cq).map (machine.write qA) = w.map cq :=
  map_map_of (fun b => by cases b <;> rfl) w

theorem map_wW_cq (w : List Bool) : (w.map cq).map (machine.write qW) = w.map cq :=
  map_map_of (fun b => by cases b <;> rfl) w

/-- A coded word passes a test that both of its letters pass. -/
theorem all_map_bool {f : Bool → Fin 3} {p : Fin 3 → Bool} (h : ∀ b, p (f b) = true)
    (w : List Bool) : (w.map f).all p = true := by
  rw [List.all_map, List.all_eq_true]
  exact fun b _ => h b

/-- Bring every tape in the context to one normal form: appends nested to the
    right, reversals and maps pushed to the leaves, runs of a known length
    unfolded at the front, and the symbols a state writes computed. Extra
    rewrite rules go in the brackets. -/
local macro "tape_nf" "[" rules:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil,
    List.reverse_append, List.reverse_cons, List.reverse_nil, List.reverse_reverse,
    List.reverse_replicate, List.map_append, List.map_cons, List.map_nil, List.map_reverse,
    List.map_replicate, List.replicate_succ, replicate_append_cons,
    write_qL0_T0, write_qR_T0, write_qW_T0, write_qW_T1, cq_false, cq_true,
    map_wR_cB, map_wR1_cq, map_wA_cq, map_wW_cq,
    $rules,*] at *)

/-! ## Reaching in at least one step -/

/-- `c'` is reached from `c` in at least one step. -/
def ReachesP (c c' : Config 8 3) : Prop := ∃ k, 0 < k ∧ iter (step machine) k c = c'

theorem ReachesP.trans_reaches {c c₁ c' : Config 8 3} (h₁ : ReachesP c c₁)
    (h₂ : Reaches machine c₁ c') : ReachesP c c' := by
  obtain ⟨a, ha, rfl⟩ := h₁
  obtain ⟨b, rfl⟩ := h₂
  exact ⟨a + b, by omega, by rw [iter_add, run_eq_iter]⟩

theorem ReachesP.reaches {c c' : Config 8 3} (h : ReachesP c c') : Reaches machine c c' := by
  obtain ⟨k, _, rfl⟩ := h
  exact ⟨k, run_eq_iter machine k c⟩

/-- A chain and then a step is at least one step. -/
theorem ReachesP.of_reaches_step {c c₁ c' : Config 8 3} (h₁ : Reaches machine c c₁)
    (h₂ : step machine c₁ = c') : ReachesP c c' := by
  obtain ⟨a, rfl⟩ := h₁
  exact ⟨a + 1, by omega, by rw [iter_add, ← run_eq_iter machine a c]; exact h₂⟩

/-- A chain and then at least one step is at least one step. -/
theorem ReachesP.of_reaches_trans {c c₁ c' : Config 8 3} (h₁ : Reaches machine c c₁)
    (h₂ : ReachesP c₁ c') : ReachesP c c' := by
  obtain ⟨a, rfl⟩ := h₁
  obtain ⟨b, hb, rfl⟩ := h₂
  exact ⟨a + b, by omega, by rw [iter_add, run_eq_iter]⟩

/-- A step to the right from the blank cell past the right end. -/
theorem nil_right {q q' : Fin 8} {w : Fin 3} (h : machine.trans q BL = .step w .R q')
    (L : List (Fin 3)) :
    Reaches machine (.running q (Tape.atR L [])) (.running q' (Tape.atR (w :: L) [])) :=
  Reaches.atR_right machine h L []

/-! ## The register -/

/-- The pass over the register, leftward: the state is the running XOR, and
    it is what is written. -/
theorem reg_pass : ∀ (r : List Bool) (c : Bool) (L R : List (Fin 3)),
    Reaches machine (.running (qL c) (Tape.atL (r.map cB ++ L) R))
      (.running (qL (outAux c r)) (Tape.atL L (((pxorAux c r).map cB).reverse ++ R)))
  | [], _, _, _ => Reaches.refl _ _
  | b :: r, c, L, R => by
    have s1 := Reaches.atL_left machine (q := qL c) (a := cB b) (w := cB (c ^^ b))
      (q' := qL (c ^^ b)) (by cases c <;> cases b <;> rfl) (r.map cB ++ L) R
    have s2 := reg_pass r (c ^^ b) L (cB (c ^^ b) :: R)
    simp only [pxorAux, outAux, List.map_cons, List.reverse_cons, List.append_assoc,
      List.cons_append, List.nil_append] at *
    exact s1.trans s2

/-- A visit to the register of the string `a :: s`, from rest, over `g`
    consumed cells: the head comes back to the separator in state `R_a`, and
    the register is that of `s ++ [a]`. -/
theorem ask (n : Nat) (a : Bool) (s : List Bool) (h : (a :: s).length = 2 ^ n) (g : Nat)
    (R : List (Fin 3)) :
    ReachesP
      (.running qL0 (Tape.atL (replicate g T0 ++ ((enc n (a :: s)).map cB ++ [BL])) R))
      (.running (qR a) (Tape.atR (replicate g T0 ++ ((enc n (s ++ [a])).map cB ++ [BL])) R)) := by
  have s1 := Reaches.sweepL machine qL0 (replicate g T0) (all_replicate_of (by decide) g)
    ((enc n (a :: s)).map cB ++ [BL]) R
  have s2 := reg_pass (enc n (a :: s)) false [BL] (replicate g T0 ++ R)
  obtain ⟨e1, e2⟩ := enc_step n a s false h
  rw [e1, e2, Bool.false_xor] at s2
  have s3 := step_atL_right machine (q := qL a) (a := BL) (w := BL) (q' := qR a)
    (by cases a <;> rfl) [] (((enc n (s ++ [a])).map cB).reverse ++ (replicate g T0 ++ R))
  have h4 : (((enc n (s ++ [a])).map cB).reverse ++ replicate g T0).all
      (machine.loops .R (qR a)) = true :=
    all_append_of (all_reverse_of (all_map_bool (fun b => by cases a <;> cases b <;> rfl) _))
      (all_replicate_of (by cases a <;> rfl) g)
  have s4 := Reaches.sweepR machine (qR a) (((enc n (s ++ [a])).map cB).reverse ++ replicate g T0)
    h4 [BL] R
  tape_nf []
  exact (ReachesP.of_reaches_step (s1.trans s2) s3).trans_reaches s4

/-! ## The trips

From the separator and back to the cell left of it. `L` is what is left of
the separator, nearest cell first. -/

/-- `R0`, the current cell a `0`: turn back at the cell. -/
theorem trip_0_closed (L T : List (Fin 3)) :
    Reaches machine (.running qR0 (Tape.atR L (BL :: T1 :: T)))
      (.running qL0 (Tape.atL L (BL :: T1 :: T))) := by
  have s1 := Reaches.atR_right machine (q := qR0) (a := BL) (w := BL) (q' := qE0) rfl L (T1 :: T)
  have s2 := Reaches.atR_left machine (q := qE0) (a := T1) (w := T1) (q' := qW) rfl (BL :: L) T
  have s3 := Reaches.atL_left machine (q := qW) (a := BL) (w := BL) (q' := qL0) rfl L (T1 :: T)
  exact s1.trans (s2.trans s3)

/-- `R0`, the current cell a `1`: `R1` crosses the queue and writes a `1`,
    `E1` a `0` after it. -/
theorem trip_0_open (L : List (Fin 3)) (u : List Bool) :
    Reaches machine (.running qR0 (Tape.atR L (BL :: T0 :: u.map cq)))
      (.running qL0 (Tape.atL L (BL :: T0 :: (u ++ [true, false]).map cq))) := by
  have s1 := Reaches.atR_right machine (q := qR0) (a := BL) (w := BL) (q' := qE0) rfl L
    (T0 :: u.map cq)
  have s2 := Reaches.atR_right machine (q := qE0) (a := T0) (w := T0) (q' := qR1) rfl (BL :: L)
    (u.map cq)
  have s3 := Reaches.sweepR machine qR1 (u.map cq) (all_map_bool (fun b => by cases b <;> rfl) u)
    (T0 :: BL :: L) []
  have s4 := nil_right (q := qR1) (w := T0) (q' := qE1) rfl
    ((u.map cq).reverse ++ T0 :: BL :: L)
  have s5 := Reaches.atR_nil_left machine (q := qE1) (w := T1) (q' := qW) rfl
    (T0 :: ((u.map cq).reverse ++ T0 :: BL :: L))
  have h6 : (T0 :: ((u.map cq).reverse ++ [T0])).all (machine.loops .L qW) = true :=
    all_cons_of (by decide) (all_append_of
      (all_reverse_of (all_map_bool (fun b => by cases b <;> rfl) u)) (by decide))
  have s6 := Reaches.sweepL machine qW (T0 :: ((u.map cq).reverse ++ [T0])) h6 (BL :: L) [T1]
  have s7 := Reaches.atL_left machine (q := qW) (a := BL) (w := BL) (q' := qL0) rfl L
    (T0 :: (u.map cq ++ [T0, T1]))
  tape_nf []
  exact s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans s7)))))

/-- `R1`, the current cell a `0` with a cell after it: the separator becomes
    a consumed cell and the current cell the separator; `W` looks at the next
    cell and comes back. -/
theorem trip_1_closed (L : List (Fin 3)) (b : Bool) (T : List (Fin 3)) :
    Reaches machine (.running qR1 (Tape.atR L (BL :: T1 :: cq b :: T)))
      (.running qL0 (Tape.atL (T0 :: L) (BL :: cq b :: T))) := by
  have s1 := Reaches.atR_right machine (q := qR1) (a := BL) (w := T0) (q' := qE1) rfl L
    (T1 :: cq b :: T)
  have s2 := Reaches.atR_right machine (q := qE1) (a := T1) (w := BL) (q' := qW) rfl (T0 :: L)
    (cq b :: T)
  have s3 := Reaches.atR_left machine (q := qW) (a := cq b) (w := cq b) (q' := qW)
    (by cases b <;> rfl) (BL :: T0 :: L) T
  have s4 := Reaches.atL_left machine (q := qW) (a := BL) (w := BL) (q' := qL0) rfl (T0 :: L)
    (cq b :: T)
  exact s1.trans (s2.trans (s3.trans s4))

/-- `R1`, the current cell a `1`: the same move, and `A` crosses the queue
    and writes a `0`. -/
theorem trip_1_open (L : List (Fin 3)) (u : List Bool) :
    Reaches machine (.running qR1 (Tape.atR L (BL :: T0 :: u.map cq)))
      (.running qL0 (Tape.atL (T0 :: L) (BL :: (u ++ [false]).map cq))) := by
  have s1 := Reaches.atR_right machine (q := qR1) (a := BL) (w := T0) (q' := qE1) rfl L
    (T0 :: u.map cq)
  have s2 := Reaches.atR_right machine (q := qE1) (a := T0) (w := BL) (q' := qA) rfl (T0 :: L)
    (u.map cq)
  have s3 := Reaches.sweepR machine qA (u.map cq) (all_map_bool (fun b => by cases b <;> rfl) u)
    (BL :: T0 :: L) []
  have s4 := Reaches.atR_nil_left machine (q := qA) (w := T1) (q' := qW) rfl
    ((u.map cq).reverse ++ BL :: T0 :: L)
  have s5 := Reaches.sweepL machine qW (u.map cq).reverse
    (all_reverse_of (all_map_bool (fun b => by cases b <;> rfl) u)) (BL :: T0 :: L) [T1]
  have s6 := Reaches.atL_left machine (q := qW) (a := BL) (w := BL) (q' := qL0) rfl (T0 :: L)
    (u.map cq ++ [T1])
  tape_nf []
  exact s1.trans (s2.trans (s3.trans (s4.trans (s5.trans s6))))

/-- `R1`, the current cell a `0` with nothing after it: `W` finds a blank and
    hands to `L0` on the new separator, `L0` turns there at once, `R0` steps
    over the blank after it, and `E0` reads a blank: the halt. -/
theorem trip_1_halt (L : List (Fin 3)) :
    Halts machine (.running qR1 (Tape.atR L [BL, T1])) :=
  ⟨6, rfl⟩

/-! ## One command -/

/-- The machine at rest: in state `L0` on the cell left of the separator,
    which is the last of `g` consumed cells or of the register for the string
    `str`; right of the separator, the queue `u`. -/
def restTape (n : Nat) (str : List Bool) (g : Nat) (u : List Bool) : Tape 3 :=
  Tape.atL (replicate g T0 ++ ((enc n str).map cB ++ [BL])) (BL :: u.map cq)

/-- The machine at rest, as a configuration. -/
def Rest (n : Nat) (str : List Bool) (g : Nat) (u : List Bool) : Config 8 3 :=
  .running qL0 (restTape n str g u)

/-- `false`, the current cell a `0`: nothing. -/
theorem cmd_0_closed (n : Nat) (s : List Bool) (h : (false :: s).length = 2 ^ n) (g : Nat)
    (u : List Bool) :
    ReachesP (Rest n (false :: s) g (false :: u)) (Rest n (s ++ [false]) g (false :: u)) :=
  (ask n false s h g _).trans_reaches (trip_0_closed _ _)

/-- `false`, the current cell a `1`: the pair `1 0` is appended. -/
theorem cmd_0_open (n : Nat) (s : List Bool) (h : (false :: s).length = 2 ^ n) (g : Nat)
    (u : List Bool) :
    ReachesP (Rest n (false :: s) g (true :: u))
      (Rest n (s ++ [false]) g (true :: (u ++ [true, false]))) :=
  (ask n false s h g _).trans_reaches (trip_0_open _ u)

/-- `true`, the current cell a `0` with a cell after it: that cell is the
    current cell now. -/
theorem cmd_1_closed (n : Nat) (s : List Bool) (h : (true :: s).length = 2 ^ n) (g : Nat)
    (b : Bool) (u : List Bool) :
    ReachesP (Rest n (true :: s) g (false :: b :: u)) (Rest n (s ++ [true]) (g + 1) (b :: u)) :=
  (ask n true s h g _).trans_reaches (trip_1_closed _ b _)

/-- `true`, the current cell a `1`: the next cell is the current cell now,
    and a `0` is appended. -/
theorem cmd_1_open (n : Nat) (s : List Bool) (h : (true :: s).length = 2 ^ n) (g : Nat)
    (u : List Bool) :
    ReachesP (Rest n (true :: s) g (true :: u)) (Rest n (s ++ [true]) (g + 1) (u ++ [false])) :=
  (ask n true s h g _).trans_reaches (trip_1_open _ u)

/-- `true`, the current cell a `0` and the last: the machine halts. -/
theorem cmd_1_halt (n : Nat) (s : List Bool) (h : (true :: s).length = 2 ^ n) (g : Nat) :
    Halts machine (Rest n (true :: s) g [false]) :=
  (ask n true s h g _).reaches.halts_of (trip_1_halt _)

/-! ## The commands of a run -/

/-- At a `0`, `k` commands `false` go by. -/
theorem zeros_closed (n g : Nat) (u : List Bool) : ∀ (k : Nat) (s : List Bool),
    (replicate k false ++ s).length = 2 ^ n →
    Reaches machine (Rest n (replicate k false ++ s) g (false :: u))
      (Rest n (s ++ replicate k false) g (false :: u))
  | 0, s, _ => by
    rw [List.replicate_zero, List.nil_append, List.append_nil]
    exact Reaches.refl _ _
  | k + 1, s, h => by
    have e1 : replicate (k + 1) false ++ s = false :: (replicate k false ++ s) := by
      rw [List.replicate_succ, List.cons_append]
    have e2 : replicate k false ++ s ++ [false] = replicate k false ++ (s ++ [false]) :=
      List.append_assoc _ _ _
    have e3 : s ++ replicate (k + 1) false = (s ++ [false]) ++ replicate k false := by
      rw [List.replicate_succ, List.append_assoc]
      rfl
    rw [e1] at h ⊢
    have s1 := (cmd_0_closed n _ h g u).reaches
    rw [e2] at s1
    have h' : (replicate k false ++ (s ++ [false])).length = 2 ^ n := by
      simp only [List.length_append, List.length_cons, List.length_replicate,
        List.length_nil] at h ⊢
      omega
    have s2 := zeros_closed n g u k (s ++ [false]) h'
    rw [e3]
    exact s1.trans s2

/-- At a `1`, `k` commands `false` append `k` pairs `1 0`. -/
theorem zeros_open (n g : Nat) : ∀ (k : Nat) (s u : List Bool),
    (replicate k false ++ s).length = 2 ^ n →
    Reaches machine (Rest n (replicate k false ++ s) g (true :: u))
      (Rest n (s ++ replicate k false) g (true :: (u ++ pairs k)))
  | 0, s, u, _ => by
    rw [List.replicate_zero, List.nil_append, List.append_nil]
    show Reaches machine _ (Rest n s g (true :: (u ++ [])))
    rw [List.append_nil]
    exact Reaches.refl _ _
  | k + 1, s, u, h => by
    have e1 : replicate (k + 1) false ++ s = false :: (replicate k false ++ s) := by
      rw [List.replicate_succ, List.cons_append]
    have e2 : replicate k false ++ s ++ [false] = replicate k false ++ (s ++ [false]) :=
      List.append_assoc _ _ _
    have e3 : s ++ replicate (k + 1) false = (s ++ [false]) ++ replicate k false := by
      rw [List.replicate_succ, List.append_assoc]
      rfl
    have e4 : u ++ pairs (k + 1) = (u ++ [true, false]) ++ pairs k := by
      rw [List.append_assoc]
      rfl
    rw [e1] at h ⊢
    have s1 := (cmd_0_open n _ h g u).reaches
    rw [e2] at s1
    have h' : (replicate k false ++ (s ++ [false])).length = 2 ^ n := by
      simp only [List.length_append, List.length_cons, List.length_replicate,
        List.length_nil] at h ⊢
      omega
    have s2 := zeros_open n g k (s ++ [false]) (u ++ [true, false]) h'
    rw [e3, e4]
    exact s1.trans s2

theorem blk_append (m : Nat) (s : List Bool) :
    blk m ++ s = replicate m false ++ true :: s := by
  rw [blk, List.append_assoc]
  rfl

theorem append_blk (m : Nat) (s : List Bool) :
    s ++ blk m = (s ++ replicate m false) ++ [true] := by
  rw [blk, List.append_assoc]

/-- The length of the string once the appends of a block have gone to its
    back. -/
theorem length_after (m n : Nat) (s : List Bool) (h : (blk m ++ s).length = 2 ^ n) :
    (true :: (s ++ replicate m false)).length = 2 ^ n := by
  rw [blk_append] at h
  simp only [List.length_append, List.length_cons, List.length_replicate] at h ⊢
  omega

/-- A run at a `0` with a cell after it: nothing is appended, and the next
    cell is the current cell. -/
theorem block_closed (n g m : Nat) (s : List Bool) (b : Bool) (u : List Bool)
    (h : (blk m ++ s).length = 2 ^ n) :
    ReachesP (Rest n (blk m ++ s) g (false :: b :: u)) (Rest n (s ++ blk m) (g + 1) (b :: u)) := by
  rw [blk_append] at h ⊢
  have s1 := zeros_closed n g (b :: u) m (true :: s) h
  have s2 := cmd_1_closed n (s ++ replicate m false) (length_after m n s (by rw [blk_append]; exact h))
    g b u
  rw [append_blk]
  exact ReachesP.of_reaches_trans s1 s2

/-- A run `m` at a `1`: `m` pairs `1 0` and a `0` are appended, and the next
    cell is the current cell. -/
theorem block_open (n g m : Nat) (s u : List Bool) (h : (blk m ++ s).length = 2 ^ n) :
    ReachesP (Rest n (blk m ++ s) g (true :: u))
      (Rest n (s ++ blk m) (g + 1) (u ++ pairs m ++ [false])) := by
  rw [blk_append] at h ⊢
  have s1 := zeros_open n g m (true :: s) u h
  have s2 := cmd_1_open n (s ++ replicate m false) (length_after m n s (by rw [blk_append]; exact h))
    g (u ++ pairs m)
  rw [append_blk]
  exact ReachesP.of_reaches_trans s1 s2

/-- A run at a `0` that is the last cell: the machine halts. -/
theorem block_halt (n g m : Nat) (s : List Bool) (h : (blk m ++ s).length = 2 ^ n) :
    Halts machine (Rest n (blk m ++ s) g [false]) := by
  rw [blk_append] at h ⊢
  have s1 := zeros_closed n g [] m (true :: s) h
  exact s1.halts_of
    (cmd_1_halt n (s ++ replicate m false) (length_after m n s (by rw [blk_append]; exact h)) g)

end M8N3

end Utmost
