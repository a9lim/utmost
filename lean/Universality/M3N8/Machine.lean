import Utmost.Sweep
import Universality.M3N8.Skip

/-!
# The (3, 8) machine, command by command

The machine, its symbols, and what it does with one command. The tape is

    _   0 1 1 … 0     s s … s   S|T    s t … t   W
        register      consumed  gate   queue     end

and the machine rests in state `L` on the blank left of the register
(`Rest`). From there it makes one round trip:

- **Register** (`ask`). `R0` and `R1` carry the running XOR to the right, so
  the register becomes its own prefix XOR and the head leaves it in `R_c`,
  `c` the new last cell. By `M2N14.enc_step`, for the register of the string
  `a :: s` that is `c = a`, and the register left behind is that of
  `s ++ [a]`.
- **Trip.** An `R` state turns lower case to upper as it crosses; `L` on the
  way home turns upper to lower, and lower to upper where no `R` state has
  crossed. So an upper-case cell standing in the word is a gate, and the
  whole way home is one sweep in state `L` (`home`). The four trips:

      R0, gate S    turn back at the gate                  trip_0S
      R0, gate T    cross the queue, append a `t`          trip_0T
      R1, gate T    cross, append an `s`, gate becomes S   trip_1T
      R1, gate S    step past the gate in state `L`: the
                    next cell becomes the gate, or the
                    machine halts on `W`                   trip_1S, trip_1S_halt

`cmd_0S` … `cmd_1S` are a command each, from rest to rest in at least one
step, and `block_S0`, `block_S1`, `block_T` are the commands of a whole run,
`true` and `m` times `false`, read off the front of the register's string
and left at its back.
-/

namespace Utmost

namespace M3N8

open List (replicate)
open M2N14 (enc pxorAux outAux enc_step)

/-- Standard-format TM (3, 8): `0RB1LA2LA5LA6LA3LA4LA---_7LA1RB2RC5RB6RB5LA4RB6RB_---2RC1RB5RC6RC5RA3RC5RB` -/
def machine : Utmost.TM 3 8 where
  trans q s := match q.val, s.val with
  | 0, 0 => .step ⟨0, by omega⟩ .R ⟨1, by omega⟩
  | 0, 1 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | 0, 2 => .step ⟨2, by omega⟩ .L ⟨0, by omega⟩
  | 0, 3 => .step ⟨5, by omega⟩ .L ⟨0, by omega⟩
  | 0, 4 => .step ⟨6, by omega⟩ .L ⟨0, by omega⟩
  | 0, 5 => .step ⟨3, by omega⟩ .L ⟨0, by omega⟩
  | 0, 6 => .step ⟨4, by omega⟩ .L ⟨0, by omega⟩
  | 0, 7 => .halt
  | 1, 0 => .step ⟨7, by omega⟩ .L ⟨0, by omega⟩
  | 1, 1 => .step ⟨1, by omega⟩ .R ⟨1, by omega⟩
  | 1, 2 => .step ⟨2, by omega⟩ .R ⟨2, by omega⟩
  | 1, 3 => .step ⟨5, by omega⟩ .R ⟨1, by omega⟩
  | 1, 4 => .step ⟨6, by omega⟩ .R ⟨1, by omega⟩
  | 1, 5 => .step ⟨5, by omega⟩ .L ⟨0, by omega⟩
  | 1, 6 => .step ⟨4, by omega⟩ .R ⟨1, by omega⟩
  | 1, 7 => .step ⟨6, by omega⟩ .R ⟨1, by omega⟩
  | 2, 0 => .halt
  | 2, 1 => .step ⟨2, by omega⟩ .R ⟨2, by omega⟩
  | 2, 2 => .step ⟨1, by omega⟩ .R ⟨1, by omega⟩
  | 2, 3 => .step ⟨5, by omega⟩ .R ⟨2, by omega⟩
  | 2, 4 => .step ⟨6, by omega⟩ .R ⟨2, by omega⟩
  | 2, 5 => .step ⟨5, by omega⟩ .R ⟨0, by omega⟩
  | 2, 6 => .step ⟨3, by omega⟩ .R ⟨2, by omega⟩
  | 2, 7 => .step ⟨5, by omega⟩ .R ⟨1, by omega⟩
  | _, _ => .halt

/-! ## Symbols and states

`_ 0 1 s t S T W`, in that order; states `L R0 R1`. -/

/-- `_`, the blank, which is also the left end of the register. -/
abbrev BL : Fin 8 := 0
/-- `0`, a `false` of the register. -/
abbrev B0 : Fin 8 := 1
/-- `1`, a `true` of the register. -/
abbrev B1 : Fin 8 := 2
/-- `s`, a `false` of the word at rest. -/
abbrev Sl : Fin 8 := 3
/-- `t`, a `true` of the word at rest. -/
abbrev Tl : Fin 8 := 4
/-- `S`, a `false` of the word, crossed; standing in the word, a closed gate. -/
abbrev Su : Fin 8 := 5
/-- `T`, a `true` of the word, crossed; standing in the word, an open gate. -/
abbrev Tu : Fin 8 := 6
/-- `W`, the end of the word. -/
abbrev W : Fin 8 := 7

/-- `L`: the way home, and the start. -/
abbrev qL : Fin 3 := 0
/-- `R0`: outward with the command `false`. -/
abbrev qR0 : Fin 3 := 1
/-- `R1`: outward with the command `true`. -/
abbrev qR1 : Fin 3 := 2

/-- The outward state that carries the bit `c`. -/
def qR : Bool → Fin 3
  | false => qR0
  | true => qR1

/-- A bit of the register. -/
def cB : Bool → Fin 8
  | false => B0
  | true => B1

/-- A bit of the word at rest. -/
def cl : Bool → Fin 8
  | false => Sl
  | true => Tl

/-- A bit of the word, crossed; the gate. -/
def cu : Bool → Fin 8
  | false => Su
  | true => Tu

/-! ## What each state writes -/

theorem write_qL_Su : machine.write qL Su = Sl := rfl
theorem write_qL_Tu : machine.write qL Tu = Tl := rfl
theorem write_qL_Sl : machine.write qL Sl = Su := rfl
theorem write_qL_Tl : machine.write qL Tl = Tu := rfl
theorem write_qR0_Sl : machine.write qR0 Sl = Su := rfl
theorem write_qR1_Sl : machine.write qR1 Sl = Su := rfl
theorem cl_false : cl false = Sl := rfl
theorem cl_true : cl true = Tl := rfl
theorem cu_false : cu false = Su := rfl
theorem cu_true : cu true = Tu := rfl

theorem map_map_of {f g : Bool → Fin 8} {h : Fin 8 → Fin 8} (hfg : ∀ b, h (f b) = g b)
    (w : List Bool) : (w.map f).map h = w.map g := by
  rw [List.map_map]
  exact List.map_congr_left fun b _ => hfg b

theorem map_wL_cB (w : List Bool) : (w.map cB).map (machine.write qL) = w.map cB :=
  map_map_of (fun b => by cases b <;> rfl) w

theorem map_wL_cu (w : List Bool) : (w.map cu).map (machine.write qL) = w.map cl :=
  map_map_of (fun b => by cases b <;> rfl) w

theorem map_wR0_cl (w : List Bool) : (w.map cl).map (machine.write qR0) = w.map cu :=
  map_map_of (fun b => by cases b <;> rfl) w

theorem map_wR1_cl (w : List Bool) : (w.map cl).map (machine.write qR1) = w.map cu :=
  map_map_of (fun b => by cases b <;> rfl) w

/-- A coded word passes a test that both of its letters pass. -/
theorem all_map_bool {f : Bool → Fin 8} {p : Fin 8 → Bool} (h : ∀ b, p (f b) = true)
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
    write_qL_Su, write_qL_Tu, write_qL_Sl, write_qL_Tl, write_qR0_Sl, write_qR1_Sl,
    cl_false, cl_true, cu_false, cu_true,
    map_wL_cB, map_wL_cu, map_wR0_cl, map_wR1_cl,
    $rules,*] at *)

/-! ## Reaching in at least one step -/

/-- `c'` is reached from `c` in at least one step. -/
def ReachesP (c c' : Config 3 8) : Prop := ∃ k, 0 < k ∧ iter (step machine) k c = c'

theorem ReachesP.trans_reaches {c c₁ c' : Config 3 8} (h₁ : ReachesP c c₁)
    (h₂ : Reaches machine c₁ c') : ReachesP c c' := by
  obtain ⟨a, ha, rfl⟩ := h₁
  obtain ⟨b, rfl⟩ := h₂
  exact ⟨a + b, by omega, by rw [iter_add, run_eq_iter]⟩

theorem ReachesP.reaches {c c' : Config 3 8} (h : ReachesP c c') : Reaches machine c c' := by
  obtain ⟨k, _, rfl⟩ := h
  exact ⟨k, run_eq_iter machine k c⟩

/-! ## The register -/

/-- The pass over the register: the state is the running XOR, and it is what
    is written. -/
theorem reg_pass : ∀ (r : List Bool) (c : Bool) (L R : List (Fin 8)),
    Reaches machine (.running (qR c) (Tape.atR L (r.map cB ++ R)))
      (.running (qR (outAux c r)) (Tape.atR (((pxorAux c r).map cB).reverse ++ L) R))
  | [], _, _, _ => Reaches.refl _ _
  | b :: r, c, L, R => by
    have s1 := Reaches.atR_right machine (q := qR c) (a := cB b) (w := cB (c ^^ b))
      (q' := qR (c ^^ b)) (by cases c <;> cases b <;> rfl) L (r.map cB ++ R)
    have s2 := reg_pass r (c ^^ b) (cB (c ^^ b) :: L) R
    simp only [pxorAux, outAux, List.map_cons, List.reverse_cons, List.append_assoc,
      List.cons_append, List.nil_append] at *
    exact s1.trans s2

/-- A visit to the register of the string `a :: s`, from rest: the head
    leaves it to the right in state `R_a`, and the register is that of
    `s ++ [a]`. -/
theorem ask (n : Nat) (a : Bool) (s : List Bool) (h : (a :: s).length = 2 ^ n)
    (R : List (Fin 8)) :
    ReachesP (.running qL (Tape.atR [] (BL :: ((enc n (a :: s)).map cB ++ R))))
      (.running (qR a) (Tape.atR (((enc n (s ++ [a])).map cB).reverse ++ [BL]) R)) := by
  have s1 := step_atR_right machine (q := qL) (a := BL) (w := BL) (q' := qR0) rfl []
    ((enc n (a :: s)).map cB ++ R)
  have s2 := reg_pass (enc n (a :: s)) false [BL] R
  obtain ⟨e1, e2⟩ := enc_step n a s false h
  rw [e1, e2, Bool.false_xor] at s2
  exact Reaches.iter_pos s1 s2

/-- The way home: state `L` runs left over the word and the register to the
    blank, in one sweep. -/
theorem home (r : List Bool) (ys : List (Fin 8)) (hys : ys.all (machine.loops .L qL) = true)
    (R : List (Fin 8)) :
    Reaches machine (.running qL (Tape.atL (ys ++ ((r.map cB).reverse ++ [BL])) R))
      (.running qL
        (Tape.atR [] (BL :: (r.map cB ++ (ys.reverse.map (machine.write qL) ++ R))))) := by
  have h : (ys ++ (r.map cB).reverse).all (machine.loops .L qL) = true :=
    all_append_of hys (all_reverse_of (all_map_bool (fun b => by cases b <;> rfl) r))
  have s := Reaches.sweepL machine qL (ys ++ (r.map cB).reverse) h [BL] R
  simp only [List.append_assoc, List.reverse_append, List.reverse_reverse, List.map_append,
    map_wL_cB] at s
  exact s

/-! ## The four trips

`r` is the register and `g` the number of consumed cells. -/

/-- `R0` at a closed gate turns back. -/
theorem trip_0S (r : List Bool) (g : Nat) (T : List (Fin 8)) :
    Reaches machine
      (.running qR0 (Tape.atR ((r.map cB).reverse ++ [BL]) (replicate g Sl ++ Su :: T)))
      (.running qL (Tape.atR [] (BL :: (r.map cB ++ (replicate g Sl ++ Su :: T))))) := by
  have s1 := Reaches.sweepR machine qR0 (replicate g Sl) (all_replicate_of (by decide) g)
    ((r.map cB).reverse ++ [BL]) (Su :: T)
  have s2 := Reaches.atR_left machine (q := qR0) (a := Su) (w := Su) (q' := qL) rfl
    (replicate g Su ++ ((r.map cB).reverse ++ [BL])) T
  have s3 := home r (replicate g Su) (all_replicate_of (by decide) g) (Su :: T)
  tape_nf []
  exact s1.trans (s2.trans s3)

/-- `R0` at an open gate crosses the queue and appends a `t`. -/
theorem trip_0T (r : List Bool) (g : Nat) (u : List Bool) :
    Reaches machine
      (.running qR0 (Tape.atR ((r.map cB).reverse ++ [BL])
        (replicate g Sl ++ Tu :: (u.map cl ++ [W]))))
      (.running qL (Tape.atR [] (BL :: (r.map cB ++
        (replicate g Sl ++ Tu :: ((u ++ [true]).map cl ++ [W])))))) := by
  have s1 := Reaches.sweepR machine qR0 (replicate g Sl) (all_replicate_of (by decide) g)
    ((r.map cB).reverse ++ [BL]) (Tu :: (u.map cl ++ [W]))
  have s2 := Reaches.atR_right machine (q := qR0) (a := Tu) (w := Tl) (q' := qR0) rfl
    (replicate g Su ++ ((r.map cB).reverse ++ [BL])) (u.map cl ++ [W])
  have s3 := Reaches.sweepR machine qR0 (u.map cl) (all_map_bool (fun b => by cases b <;> rfl) u)
    (Tl :: (replicate g Su ++ ((r.map cB).reverse ++ [BL]))) [W]
  have s4 := Reaches.atR_right machine (q := qR0) (a := W) (w := Tu) (q' := qR0) rfl
    ((u.map cu).reverse ++ Tl :: (replicate g Su ++ ((r.map cB).reverse ++ [BL]))) []
  have s5 := Reaches.atR_nil_left machine (q := qR0) (w := W) (q' := qL) rfl
    (Tu :: ((u.map cu).reverse ++ Tl :: (replicate g Su ++ ((r.map cB).reverse ++ [BL]))))
  have h6 : (Tu :: ((u.map cu).reverse ++ Tl :: replicate g Su)).all
      (machine.loops .L qL) = true :=
    all_cons_of (by decide) (all_append_of
      (all_reverse_of (all_map_bool (fun b => by cases b <;> rfl) u))
      (all_cons_of (by decide) (all_replicate_of (by decide) g)))
  have s6 := home r (Tu :: ((u.map cu).reverse ++ Tl :: replicate g Su)) h6 [W]
  tape_nf []
  exact s1.trans (s2.trans (s3.trans (s4.trans (s5.trans s6))))

/-- `R1` at an open gate crosses the queue, appends an `s`, and the gate
    comes back closed. -/
theorem trip_1T (r : List Bool) (g : Nat) (u : List Bool) :
    Reaches machine
      (.running qR1 (Tape.atR ((r.map cB).reverse ++ [BL])
        (replicate g Sl ++ Tu :: (u.map cl ++ [W]))))
      (.running qL (Tape.atR [] (BL :: (r.map cB ++
        (replicate g Sl ++ Su :: ((u ++ [false]).map cl ++ [W])))))) := by
  have s1 := Reaches.sweepR machine qR1 (replicate g Sl) (all_replicate_of (by decide) g)
    ((r.map cB).reverse ++ [BL]) (Tu :: (u.map cl ++ [W]))
  have s2 := Reaches.atR_right machine (q := qR1) (a := Tu) (w := Sl) (q' := qR1) rfl
    (replicate g Su ++ ((r.map cB).reverse ++ [BL])) (u.map cl ++ [W])
  have s3 := Reaches.sweepR machine qR1 (u.map cl) (all_map_bool (fun b => by cases b <;> rfl) u)
    (Sl :: (replicate g Su ++ ((r.map cB).reverse ++ [BL]))) [W]
  have s4 := Reaches.atR_right machine (q := qR1) (a := W) (w := Su) (q' := qR0) rfl
    ((u.map cu).reverse ++ Sl :: (replicate g Su ++ ((r.map cB).reverse ++ [BL]))) []
  have s5 := Reaches.atR_nil_left machine (q := qR0) (w := W) (q' := qL) rfl
    (Su :: ((u.map cu).reverse ++ Sl :: (replicate g Su ++ ((r.map cB).reverse ++ [BL]))))
  have h6 : (Su :: ((u.map cu).reverse ++ Sl :: replicate g Su)).all
      (machine.loops .L qL) = true :=
    all_cons_of (by decide) (all_append_of
      (all_reverse_of (all_map_bool (fun b => by cases b <;> rfl) u))
      (all_cons_of (by decide) (all_replicate_of (by decide) g)))
  have s6 := home r (Su :: ((u.map cu).reverse ++ Sl :: replicate g Su)) h6 [W]
  tape_nf []
  exact s1.trans (s2.trans (s3.trans (s4.trans (s5.trans s6))))

/-- `R1` at a closed gate steps past it in state `L`, which raises the next
    cell of the queue: that cell is the gate now, and the old gate is one
    more consumed cell. -/
theorem trip_1S (r : List Bool) (g : Nat) (b : Bool) (T : List (Fin 8)) :
    Reaches machine
      (.running qR1 (Tape.atR ((r.map cB).reverse ++ [BL]) (replicate g Sl ++ Su :: cl b :: T)))
      (.running qL (Tape.atR [] (BL :: (r.map cB ++ (replicate (g + 1) Sl ++ cu b :: T))))) := by
  have s1 := Reaches.sweepR machine qR1 (replicate g Sl) (all_replicate_of (by decide) g)
    ((r.map cB).reverse ++ [BL]) (Su :: cl b :: T)
  have s2 := Reaches.atR_right machine (q := qR1) (a := Su) (w := Su) (q' := qL) rfl
    (replicate g Su ++ ((r.map cB).reverse ++ [BL])) (cl b :: T)
  have s3 := Reaches.atR_left machine (q := qL) (a := cl b) (w := cu b) (q' := qL)
    (by cases b <;> rfl) (Su :: (replicate g Su ++ ((r.map cB).reverse ++ [BL]))) T
  have s4 := home r (Su :: replicate g Su)
    (all_cons_of (by decide) (all_replicate_of (by decide) g)) (cu b :: T)
  tape_nf []
  exact s1.trans (s2.trans (s3.trans s4))

/-- `R1` at a closed gate with nothing behind it: state `L` lands on `W` and
    the machine halts. -/
theorem trip_1S_halt (r : List Bool) (g : Nat) :
    Halts machine
      (.running qR1 (Tape.atR ((r.map cB).reverse ++ [BL]) (replicate g Sl ++ [Su, W]))) := by
  have s1 := Reaches.sweepR machine qR1 (replicate g Sl) (all_replicate_of (by decide) g)
    ((r.map cB).reverse ++ [BL]) [Su, W]
  have s2 := Reaches.atR_right machine (q := qR1) (a := Su) (w := Su) (q' := qL) rfl
    (replicate g Su ++ ((r.map cB).reverse ++ [BL])) [W]
  tape_nf []
  exact (s1.trans (s2.trans (Reaches.of_step rfl))).halts rfl

/-! ## One command -/

/-- The machine at rest: in state `L` on the blank left of the register for
    the string `str`, then `g` consumed cells, the gate `G`, the queue `u` and
    the end marker. -/
def restTape (n : Nat) (str : List Bool) (g : Nat) (G : Bool) (u : List Bool) : Tape 8 :=
  Tape.atR [] (BL :: ((enc n str).map cB ++ (replicate g Sl ++ cu G :: (u.map cl ++ [W]))))

/-- The machine at rest, as a configuration. -/
def Rest (n : Nat) (str : List Bool) (g : Nat) (G : Bool) (u : List Bool) : Config 3 8 :=
  .running qL (restTape n str g G u)

/-- `false` at a closed gate: nothing. -/
theorem cmd_0S (n : Nat) (s : List Bool) (h : (false :: s).length = 2 ^ n) (g : Nat)
    (u : List Bool) :
    ReachesP (Rest n (false :: s) g false u) (Rest n (s ++ [false]) g false u) :=
  (ask n false s h _).trans_reaches (trip_0S _ g _)

/-- `false` at an open gate: a `true` is appended. -/
theorem cmd_0T (n : Nat) (s : List Bool) (h : (false :: s).length = 2 ^ n) (g : Nat)
    (u : List Bool) :
    ReachesP (Rest n (false :: s) g true u) (Rest n (s ++ [false]) g true (u ++ [true])) :=
  (ask n false s h _).trans_reaches (trip_0T _ g u)

/-- `true` at an open gate: a `false` is appended and the gate closes. -/
theorem cmd_1T (n : Nat) (s : List Bool) (h : (true :: s).length = 2 ^ n) (g : Nat)
    (u : List Bool) :
    ReachesP (Rest n (true :: s) g true u) (Rest n (s ++ [true]) g false (u ++ [false])) :=
  (ask n true s h _).trans_reaches (trip_1T _ g u)

/-- `true` at a closed gate: the first cell of the queue becomes the gate. -/
theorem cmd_1S (n : Nat) (s : List Bool) (h : (true :: s).length = 2 ^ n) (g : Nat) (b : Bool)
    (u : List Bool) :
    ReachesP (Rest n (true :: s) g false (b :: u)) (Rest n (s ++ [true]) (g + 1) b u) :=
  (ask n true s h _).trans_reaches (trip_1S _ g b _)

/-- `true` at a closed gate with an empty queue: the machine halts. -/
theorem cmd_1S_halt (n : Nat) (s : List Bool) (h : (true :: s).length = 2 ^ n) (g : Nat) :
    Halts machine (Rest n (true :: s) g false []) :=
  (ask n true s h _).reaches.halts_of (trip_1S_halt _ g)

/-! ## The commands of a run -/

/-- A closed gate lets `k` commands `false` go by. -/
theorem zeros_S (n g : Nat) (u : List Bool) : ∀ (k : Nat) (s : List Bool),
    (replicate k false ++ s).length = 2 ^ n →
    Reaches machine (Rest n (replicate k false ++ s) g false u)
      (Rest n (s ++ replicate k false) g false u)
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
    have s1 := (cmd_0S n _ h g u).reaches
    rw [e2] at s1
    have h' : (replicate k false ++ (s ++ [false])).length = 2 ^ n := by
      simp only [List.length_append, List.length_cons, List.length_replicate,
        List.length_nil] at h ⊢
      omega
    have s2 := zeros_S n g u k (s ++ [false]) h'
    rw [e3]
    exact s1.trans s2

/-- An open gate takes `k` commands `false`: `k` times `true` is appended. -/
theorem zeros_T (n g : Nat) : ∀ (k : Nat) (s u : List Bool),
    (replicate k false ++ s).length = 2 ^ n →
    Reaches machine (Rest n (replicate k false ++ s) g true u)
      (Rest n (s ++ replicate k false) g true (u ++ replicate k true))
  | 0, s, u, _ => by
    rw [List.replicate_zero, List.replicate_zero, List.nil_append, List.append_nil,
      List.append_nil]
    exact Reaches.refl _ _
  | k + 1, s, u, h => by
    have e1 : replicate (k + 1) false ++ s = false :: (replicate k false ++ s) := by
      rw [List.replicate_succ, List.cons_append]
    have e2 : replicate k false ++ s ++ [false] = replicate k false ++ (s ++ [false]) :=
      List.append_assoc _ _ _
    have e3 : s ++ replicate (k + 1) false = (s ++ [false]) ++ replicate k false := by
      rw [List.replicate_succ, List.append_assoc]
      rfl
    have e4 : u ++ replicate (k + 1) true = (u ++ [true]) ++ replicate k true := by
      rw [List.replicate_succ, List.append_assoc]
      rfl
    rw [e1] at h ⊢
    have s1 := (cmd_0T n _ h g u).reaches
    rw [e2] at s1
    have h' : (replicate k false ++ (s ++ [false])).length = 2 ^ n := by
      simp only [List.length_append, List.length_cons, List.length_replicate,
        List.length_nil] at h ⊢
      omega
    have s2 := zeros_T n g k (s ++ [false]) (u ++ [true]) h'
    rw [e3, e4]
    exact s1.trans s2

theorem blk_append (m : Nat) (s : List Bool) :
    blk m ++ s = true :: (replicate m false ++ s) := rfl

theorem append_blk (m : Nat) (s : List Bool) :
    s ++ blk m = (s ++ [true]) ++ replicate m false := by
  rw [List.append_assoc]
  rfl

/-- The length of the string once the dequeue of a block has gone to its
    back. -/
theorem length_after (m n : Nat) (s : List Bool) (h : (blk m ++ s).length = 2 ^ n) :
    (replicate m false ++ (s ++ [true])).length = 2 ^ n := by
  rw [blk_append] at h
  simp only [List.length_append, List.length_cons, List.length_replicate,
    List.length_nil] at h ⊢
  omega

/-- A run at a closed gate, the queue starting with `false`: the cell is
    dequeued and the gate stays closed. -/
theorem block_S0 (n g m : Nat) (s u : List Bool) (h : (blk m ++ s).length = 2 ^ n) :
    ReachesP (Rest n (blk m ++ s) g false (false :: u)) (Rest n (s ++ blk m) (g + 1) false u) := by
  have s1 := cmd_1S n (replicate m false ++ s) h g false u
  rw [List.append_assoc] at s1
  have s2 := zeros_S n (g + 1) u m (s ++ [true]) (length_after m n s h)
  rw [append_blk]
  exact s1.trans_reaches s2

/-- A run `m` at a closed gate, the queue starting with `true`: the cell is
    dequeued, the gate opens, and `m` times `true` is appended. -/
theorem block_S1 (n g m : Nat) (s u : List Bool) (h : (blk m ++ s).length = 2 ^ n) :
    ReachesP (Rest n (blk m ++ s) g false (true :: u))
      (Rest n (s ++ blk m) (g + 1) true (u ++ replicate m true)) := by
  have s1 := cmd_1S n (replicate m false ++ s) h g true u
  rw [List.append_assoc] at s1
  have s2 := zeros_T n (g + 1) m (s ++ [true]) u (length_after m n s h)
  rw [append_blk]
  exact s1.trans_reaches s2

/-- A run at an open gate: a `false` is appended, the gate closes, and the
    rest of the run goes by. -/
theorem block_T (n g m : Nat) (s u : List Bool) (h : (blk m ++ s).length = 2 ^ n) :
    ReachesP (Rest n (blk m ++ s) g true u) (Rest n (s ++ blk m) g false (u ++ [false])) := by
  have s1 := cmd_1T n (replicate m false ++ s) h g u
  rw [List.append_assoc] at s1
  have s2 := zeros_S n g (u ++ [false]) m (s ++ [true]) (length_after m n s h)
  rw [append_blk]
  exact s1.trans_reaches s2

end M3N8

end Utmost
