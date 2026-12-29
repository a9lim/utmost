import Utmost.Exempt
import Utmost.Local
import Utmost.Cell

/-!
# `1LA0LB_1LC0RD_0LA---_0RB1RD`: AT2, reduced to one statement about a word map

A hole of `(4, 2)` (code 3,757,614,821), the third member of the nested-counter family
`1LA0LB_?LC0RD_?LA---_0RB1RD`. `A`: 0 → 1LA, 1 → 0LB. `B`: 0 → 1LC, 1 → 0RD. `C`: 0 → 0LA,
1 halts. `D`: 0 → 0RB, 1 → 1RD. The notes are the "AT2 lane" section of
`decidability/targets/4x2-nested-counter.md`.

**What is proved.** `decided_of_stops`: if every frontier orbit stops (`Stops w` for every word
`w`, defined below), then `decider` decides the machine from every configuration. The hypothesis
is a statement about a word map alone, with the machine gone; `NestedAT2O2` proves it.

**The certificate.** The definitions from `machine` to `machineRank_check` are the output of

```bash
utmost rank 1LA0LB_1LC0RD_0LA---_0RB1RD --sweep --closed 'A:[0].*' \
  --closed-start 'D:11111100000001000100111[0]' --exempt 'ABCD:.*[0]' --lean machine
```

unchanged: a closed set (the walk off the left end, and a learnt closure that amounts to "no
`1 0 1` left of the head"), a four-level rank, and the right frontier exempt. Unlike its
siblings, AT2 has runs that neither halt nor enter that closed set: `CORE = 1^6 0^7 1 0^3 1 0^2 1^3`
is a translated cycler that never reads what lies left of it, so `u CORE` with a `1 0 1` in `u`
runs for ever outside it. So the decider stops on a larger set `N`: the closed set, or a frontier
visit (`D` on a blank, blanks to its right) whose word lies in the cycler family
`Σ* cf_j (T | g_0 | … | g_5)*` (`pf`). Nothing in `N` halts (`N_nonhalt`; for the family,
`pf_step` and `pf_nonhalt`: the ten cycler steps, run with the prefix abstract, and the tails).

**The word map.** The sweep has no special frontier event (`D` on `0 0` writes `0 1` and puts
`A` to its left, whether the `0 0` is written or blank), and the walk entering a word from the
right next steps past its right end in `D` or `B` without reading anything beyond it. That gives
the frontier map as two mutual recursions on words, `fg` (with fuel), and `bridge` runs each
rule on the machine with the half-tape beyond the word abstract. From the frontier every
configuration reaches the start of a frontier orbit (`frontier`), and with the rank every
configuration reaches the frontier, halts or enters the closed set (`reaches_all`).

**The statement.** `Stops w`: iterating the frontier map from `w` reaches `.stop` (a halt, or the
head leaving the word on the left, which in the blank world enters the closed set) or a word of
the cycler family. It holds for every word of at most 22 cells (exhaustive, `1 0 1`s and leading
zeros included, by direct simulation: `decidability/docket4x2/at2/stops.c`), and for every word:
`NestedAT2.stops_all` (`NestedAT2O2.lean`), a Lean proof of Gemini's proof on paper (checked by
scripts in `decidability/docket4x2/at2/neon/`). 1-ending words are closed by a sound suffix
abstraction of the two recursions (`NestedAT2Abs`, `NestedAT2O1`), and 0-ending words lose their
stem's length after a bounded excursion (`NestedAT2Big`, `NestedAT2Exc`, `NestedAT2O2`). The
decided theorem is `NestedAT2Decided.decided`; the notes are the "AT2 lane" and "AT2 in Lean"
sections of `decidability/targets/4x2-nested-counter.md`.
-/

namespace Decidability.M4N2.Counters.NestedAT2

open Utmost

def machine : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | 0, 1 => .step ⟨0, by omega⟩ .L ⟨1, by omega⟩
  | 1, 0 => .step ⟨1, by omega⟩ .L ⟨2, by omega⟩
  | 1, 1 => .step ⟨0, by omega⟩ .R ⟨3, by omega⟩
  | 2, 0 => .step ⟨0, by omega⟩ .L ⟨0, by omega⟩
  | 2, 1 => .halt
  | 3, 0 => .step ⟨0, by omega⟩ .R ⟨1, by omega⟩
  | 3, 1 => .step ⟨1, by omega⟩ .R ⟨3, by omega⟩
  | _, _ => .halt

def machineClosed : Utmost.Mitm :=
  Utmost.Mitm.ofTables 4 2 6 5
    [0, 1, 2, 3, 4, 5, 2, 3, 4, 1, 5, 5]
    [0, 1, 2, 3, 4, 1, 2, 3, 4, 1]
    0xffc0affdceffc0aa81ce07c0affc0effc0aa81ceffc0affddf

theorem machineClosed_check : machineClosed.check machine = true := by decide +kernel

/-- The configurations exempted from the rank: `ABCD:.*[0]`. -/
def machineExempt : Nat → Nat → Nat → Nat → Bool :=
  Utmost.Mitm.marksOfBits 4 2 5 0x4010040100401004010040100401004010040100401004010040100401

def machineRank : List Utmost.Level := [
  .ofPacked 4 2 6 5 1 3 0x1 0x1 0x249249249 0x9249249 0x6db0db6000057586db0db6236cc6d8000000000001040000000000000000000000000001040145049200000000924000000001040000000012480000000000000001040145049200000000000000000000000000000000000000,
  .ofPacked 4 2 6 5 2 1 0x1 0x1 0x319999999999 0xdf191d9199 0x111103111000000010101d110111d0031900313000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  .ofPacked 4 2 6 5 2 2 0x1 0x1 0x60641414141414141414141 0x91018191818281914141 0x90808080000090909000000000000000a000a0009080818000a090a2800000a0a0a0000090909000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  .ofPacked 4 2 6 5 3 1 0x1 0x1 0x83c1e0f0783c1e0f0783c1e0f31 0x29349a4d269349a4d269391 0x28140a05028140a05028180000000000041209048241028140a05029048241209048241209048241209048241028140a05028140a05028180000000000041209048241028140a05029048241209048241209048241209048241028140a05028140a05028180000000000041209048241028140a05029048241209048241209048241209048241028140a05028140a05028180000000000041209048241028140a05029048241209048241209048241209048241028140a05028140a05028180000000000041209048241028140a05029048241209048241209048241209048241028140a05028140a05028180000000000048241209048028140a05029209048241208241209048248241209048]

theorem machineRank_check :
    Utmost.Rank.check (machineClosed.exempt machineExempt) machineRank machine = true := by decide +kernel

/-! ## The machine -/

abbrev sA : Fin 4 := 0
abbrev sB : Fin 4 := 1
abbrev sC : Fin 4 := 2
abbrev sD : Fin 4 := 3

/-- The blank. -/
abbrev O : Fin 2 := 0
abbrev I : Fin 2 := 1

/-- `k` blanks. -/
abbrev zeros (k : Nat) : List (Fin 2) := List.replicate k O

/-- The head of a half-tape, blank beyond its end. -/
def hd0 (l : List (Fin 2)) : Fin 2 := l.headD 0

/-- `machine` gets from `c` to `c'`. -/
abbrev Rch (c c' : Config 4 2) : Prop := Utmost.Reaches machine c c'

theorem rch_trans {a b c : Config 4 2} (h₁ : Rch a b) (h₂ : Rch b c) : Rch a c :=
  Utmost.Reaches.trans h₁ h₂

theorem rch_run {c c' : Config 4 2} (k : Nat) (h : run machine k c = c') : Rch c c' := ⟨k, h⟩

/-- `A` on the first cell of `w` (the rest of `w` to its left), `R` to its right. -/
def Ar (w R : List (Fin 2)) : Config 4 2 := .running sA ⟨w.tail, hd0 w, R⟩

/-- `D` on the first cell of `v` (the rest of `v` to its right), `l` to its left. -/
def Dc (l v : List (Fin 2)) : Config 4 2 := .running sD ⟨l, hd0 v, v.tail⟩

/-- A cell of a word. -/
def cell : Bool → Fin 2
  | true => I
  | false => O

/-- A word as a half-tape, nearest cell first. -/
abbrev tp (w : List Bool) : List (Fin 2) := w.map cell

/-- A half-tape as a word. -/
def ofTp (l : List (Fin 2)) : List Bool := l.map (fun x => x.val == 1)

theorem tp_ofTp : ∀ l : List (Fin 2), tp (ofTp l) = l
  | [] => rfl
  | ⟨0, _⟩ :: l => congrArg (O :: ·) (tp_ofTp l)
  | ⟨1, _⟩ :: l => congrArg (I :: ·) (tp_ofTp l)

theorem ofTp_tp : ∀ w : List Bool, ofTp (tp w) = w
  | [] => rfl
  | true :: w => congrArg (true :: ·) (ofTp_tp w)
  | false :: w => congrArg (false :: ·) (ofTp_tp w)

/-! ### Steps of the walk and the sweep

The walk in `A` writes `1` on a `0`, turns `0 0 1` into `0 1 0` (through `B` and `C`), turns
around on `1 1` (both become `0`, and `D` starts on the right one) and halts on `1 0 1`. The
sweep in `D` skips a `1`, zeroes the `1` of `0 1` (through `B`), and on `0 0` writes `0 1` and
puts `A` to their left. -/

theorem walk_a (L R : List (Fin 2)) : Rch (Ar (O :: L) R) (Ar L (I :: R)) :=
  rch_run 1 (by cases L <;> rfl)

theorem walk_b (L R : List (Fin 2)) : Rch (Ar (I :: O :: O :: L) R) (Ar L (O :: I :: O :: R)) :=
  rch_run 3 (by cases L <;> rfl)

theorem turn (L R : List (Fin 2)) : Rch (Ar (I :: I :: L) R) (Dc (O :: L) (O :: R)) :=
  rch_run 2 (by cases L <;> rfl)

theorem halt_w (L R : List (Fin 2)) : Halts machine (Ar (I :: O :: I :: L) R) :=
  ⟨3, by cases L <;> rfl⟩

theorem sw1 (l v : List (Fin 2)) : Rch (Dc l (I :: v)) (Dc (I :: l) v) :=
  rch_run 1 (by cases v <;> rfl)

theorem sw0 (l v : List (Fin 2)) : Rch (Dc l (O :: I :: v)) (Dc (O :: O :: l) v) :=
  rch_run 2 (by cases v <;> rfl)

/-- `0 0` under the sweep, written or blank. -/
theorem back (l Z : List (Fin 2)) (hZ : hd0 Z = O) :
    Rch (Dc l (O :: Z)) (Ar l (O :: I :: Z.tail)) := by
  match Z, hZ with
  | [], _ => exact rch_run 3 (by cases l <;> rfl)
  | ⟨0, _⟩ :: Z, _ => exact rch_run 3 (by cases l <;> rfl)

/-- `D` on a blank with only blanks to its right starts the walk with `0 1` to its right. -/
theorem front (l : List (Fin 2)) : ∀ j : Nat, Rch (Dc l (zeros j)) (Ar l (O :: I :: zeros (j - 2)))
  | 0 => back l [] rfl
  | 1 => back l [] rfl
  | j + 2 => back l (zeros (j + 1)) rfl

/-! ## The word map

On a word `W` (nearest cell first), `fg n true W` is where the walk entering `W` from the
right with `0 1` beyond it next puts `D` past `W`'s end (`F`), and `fg n false W` the same for
the walk entering `W 0` (`G`); `.stop` when the run halts or the head leaves `W` on the left,
`.fuel` when `n` is too small. In tape order:

    F(W 0)   = G(W) 00        G(W 0)   = G(W) 1
    F(W 11)  = G(W) 001       G(W 11)  = W 000
    F(Y 001) = F(F(Y)) 1      G(Y 001) = F(Y) 00
    F(Y 101) = G(Y 101) = stop, and F, G of ε, 1, 01 = stop. -/

/-- What `fg` returns. -/
inductive Res
  | word (c : List Bool)
  | stop
  | fuel

/-- Apply `f` to a word. -/
def Res.map (f : List Bool → List Bool) : Res → Res
  | .word c => .word (f c)
  | .stop => .stop
  | .fuel => .fuel

/-- The word map with fuel `n`: `true` for `F`, `false` for `G`. -/
def fg : Nat → Bool → List Bool → Res
  | 0, _, _ => .fuel
  | n + 1, true, false :: w => (fg n false w).map (fun c => false :: false :: c)
  | n + 1, true, true :: true :: w => (fg n false w).map (fun c => true :: false :: false :: c)
  | n + 1, true, true :: false :: false :: w =>
    match fg n true w with
    | .word c => (fg n true c).map (true :: ·)
    | .stop => .stop
    | .fuel => .fuel
  | n + 1, false, false :: w => (fg n false w).map (true :: ·)
  | _ + 1, false, true :: true :: w => .word (false :: false :: false :: w)
  | n + 1, false, true :: false :: false :: w => (fg n true w).map (fun c => false :: false :: c)
  | _ + 1, _, _ => .stop

/-- Where `fg` starts: the walk on the first cell of the word, with `0 1` then `R` beyond it
    (`F`), or on a `0` just right of the word, with `R` beyond (`G`). -/
def st : Bool → List Bool → List (Fin 2) → Config 4 2
  | true, w, R => Ar (tp w) (O :: I :: R)
  | false, w, R => Ar (O :: tp w) R

theorem map_case {f : List Bool → List Bool} {r : Res} {P : List Bool → Prop} {Q : Prop}
    (hw : ∀ c, r = .word c → P (f c)) (hs : r = .stop → Q) :
    (∀ c, r.map f = .word c → P c) ∧ (r.map f = .stop → Q) := by
  cases r with
  | word c =>
    refine ⟨fun c' h => ?_, fun h => by simp [Res.map] at h⟩
    simp only [Res.map, Res.word.injEq] at h
    subst h
    exact hw c rfl
  | stop => exact ⟨fun c' h => by simp [Res.map] at h, fun _ => hs rfl⟩
  | fuel => exact ⟨fun c' h => by simp [Res.map] at h, fun h => by simp [Res.map] at h⟩

/-! ### `fg` is total

`F` adds two cells and `G` one (`fg_len`), so the nested call `F(F(Y))` of `F(Y 0 0 1)` is on a
word shorter than `Y 0 0 1`, and fuel one more than the length is enough (`fg_total`). -/

theorem map_word {f : List Bool → List Bool} {r : Res} {c : List Bool} (h : r.map f = .word c) :
    ∃ c', r = .word c' ∧ c = f c' := by
  cases r with
  | word c' => simp only [Res.map, Res.word.injEq] at h; exact ⟨c', rfl, h.symm⟩
  | stop => simp [Res.map] at h
  | fuel => simp [Res.map] at h

theorem map_ne_fuel {f : List Bool → List Bool} {r : Res} (h : r ≠ .fuel) : r.map f ≠ .fuel := by
  cases r with
  | word c => simp [Res.map]
  | stop => simp [Res.map]
  | fuel => exact absurd rfl h

/-- How many cells `F` (`true`) and `G` (`false`) add. -/
def gain : Bool → Nat
  | true => 2
  | false => 1

/-- `F` adds two cells, `G` one. -/
theorem fg_len : ∀ (n : Nat) (b : Bool) (w c : List Bool), fg n b w = .word c →
    c.length = w.length + gain b
  | 0, _, _, _, h => by simp [fg] at h
  | n + 1, true, false :: w, c, h => by
    obtain ⟨c', h', rfl⟩ := map_word h
    have := fg_len n false w c' h'
    simp only [List.length_cons, gain] at this ⊢
    omega
  | n + 1, true, true :: true :: w, c, h => by
    obtain ⟨c', h', rfl⟩ := map_word h
    have := fg_len n false w c' h'
    simp only [List.length_cons, gain] at this ⊢
    omega
  | n + 1, true, true :: false :: false :: w, c, h => by
    have e : fg (n + 1) true (true :: false :: false :: w) =
        (match fg n true w with
         | .word c => (fg n true c).map (true :: ·)
         | .stop => .stop
         | .fuel => .fuel) := rfl
    rw [e] at h
    cases h1 : fg n true w with
    | word c₁ =>
      rw [h1] at h
      obtain ⟨c', h', rfl⟩ := map_word h
      have l1 := fg_len n true w c₁ h1
      have l2 := fg_len n true c₁ c' h'
      simp only [List.length_cons, gain] at l1 l2 ⊢
      omega
    | stop => rw [h1] at h; simp at h
    | fuel => rw [h1] at h; simp at h
  | n + 1, false, false :: w, c, h => by
    obtain ⟨c', h', rfl⟩ := map_word h
    have := fg_len n false w c' h'
    simp only [List.length_cons, gain] at this ⊢
    omega
  | n + 1, false, true :: true :: w, c, h => by
    simp only [fg, Res.word.injEq] at h
    subst h
    simp only [List.length_cons, gain]
  | n + 1, false, true :: false :: false :: w, c, h => by
    obtain ⟨c', h', rfl⟩ := map_word h
    have := fg_len n true w c' h'
    simp only [List.length_cons, gain] at this ⊢
    omega
  | n + 1, true, true :: false :: true :: w, c, h => by simp [fg] at h
  | n + 1, false, true :: false :: true :: w, c, h => by simp [fg] at h
  | n + 1, _, [], c, h => by cases ‹Bool› <;> simp [fg] at h
  | n + 1, _, [true], c, h => by cases ‹Bool› <;> simp [fg] at h
  | n + 1, _, [true, false], c, h => by cases ‹Bool› <;> simp [fg] at h

/-- Fuel one more than the length is enough. -/
theorem fg_total : ∀ (n : Nat) (b : Bool) (w : List Bool), w.length < n → fg n b w ≠ .fuel
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, true, false :: w, h =>
    map_ne_fuel (fg_total n false w (by simp only [List.length_cons] at h; omega))
  | n + 1, true, true :: true :: w, h =>
    map_ne_fuel (fg_total n false w (by simp only [List.length_cons] at h; omega))
  | n + 1, true, true :: false :: false :: w, h => by
    have e : fg (n + 1) true (true :: false :: false :: w) =
        (match fg n true w with
         | .word c => (fg n true c).map (true :: ·)
         | .stop => .stop
         | .fuel => .fuel) := rfl
    rw [e]
    have hl : w.length + 3 < n + 1 := by simp only [List.length_cons] at h; omega
    cases h1 : fg n true w with
    | word c =>
      have l1 := fg_len n true w c h1
      simp only [gain] at l1
      exact map_ne_fuel (fg_total n true c (by omega))
    | stop => simp
    | fuel => exact absurd h1 (fg_total n true w (by omega))
  | n + 1, false, false :: w, h =>
    map_ne_fuel (fg_total n false w (by simp only [List.length_cons] at h; omega))
  | n + 1, false, true :: true :: w, _ => by simp [fg]
  | n + 1, false, true :: false :: false :: w, h =>
    map_ne_fuel (fg_total n true w (by simp only [List.length_cons] at h; omega))
  | n + 1, true, true :: false :: true :: w, _ => by simp [fg]
  | n + 1, false, true :: false :: true :: w, _ => by simp [fg]
  | n + 1, b, [], _ => by cases b <;> simp [fg]
  | n + 1, b, [true], _ => by cases b <;> simp [fg]
  | n + 1, b, [true, false], _ => by cases b <;> simp [fg]

/-! ## The cycler family

`CORE = 1^6 0^7 1 0^3 1 0^2 1^3` is a translated cycler: from the frontier visit on `u CORE` the
machine makes ten frontier visits, on `u cf_j` for `j = 0, …, 9`, and comes back to
`u 0^3 1^17 CORE`, never reading `u`. Behind a cycler word the frontier map keeps two kinds of
tail: `T = 0 0 1 0 0` (`F(v T) = F(v) T`) and the six phases `g_k` of `0 0 1^7 0 0`
(`F(v g_k) = v g_{k+1}`, with a `T` after `g_1` and `g_4`, for `k < 5`, and
`F(v g_5) = F(v) g_0`). So the frontier words `Σ* cf_j (T | g_0 | … | g_5)*` go to frontier
words of the same shape, and none of them halts (`pf_nonhalt`). The words below are nearest cell
first, each with its tape-order string. -/

/-- `11111100000001000100111` -/
def cf0 : List Bool :=
  [true, true, true, false, false, true, false, false, false, true, false, false, false, false, false, false, false, true, true, true, true, true, true]

/-- `1111000110001111100100001` -/
def cf1 : List Bool :=
  [true, false, false, false, false, true, false, false, true, true, true, true, true, false, false, false, true, true, false, false, false, true, true, true, true]

/-- `111100000000000001001001001` -/
def cf2 : List Bool :=
  [true, false, false, true, false, false, true, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, true, true]

/-- `11000110001000000011111110011` -/
def cf3 : List Bool :=
  [true, true, false, false, true, true, true, true, true, true, true, false, false, false, false, false, false, false, true, false, false, false, true, true, false, false, false, true, true]

/-- `1100011000100000001111100011001` -/
def cf4 : List Bool :=
  [true, false, false, true, true, false, false, false, true, true, true, true, true, false, false, false, false, false, false, false, true, false, false, false, true, true, false, false, false, true, true]

/-- `110000000000111100001111000100111` -/
def cf5 : List Bool :=
  [true, true, true, false, false, true, false, false, false, true, true, true, true, false, false, false, false, true, true, true, true, false, false, false, false, false, false, false, false, false, false, true, true]

/-- `11000000000011110000000111100100001` -/
def cf6 : List Bool :=
  [true, false, false, false, false, true, false, false, true, true, true, true, false, false, false, false, false, false, false, true, true, true, true, false, false, false, false, false, false, false, false, false, false, true, true]

/-- `1100000000001100011111110001001001001` -/
def cf7 : List Bool :=
  [true, false, false, true, false, false, true, false, false, true, false, false, false, true, true, true, true, true, true, true, false, false, false, true, true, false, false, false, false, false, false, false, false, false, false, true, true]

/-- `110000000000000000000000000010011110011` -/
def cf8 : List Bool :=
  [true, true, false, false, true, true, true, true, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true]

/-- `11000000000000000000000000001001100011001` -/
def cf9 : List Bool :=
  [true, false, false, true, true, false, false, false, true, true, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true]

/-- `0 0 0 1^17`, what a cycle leaves behind. -/
def pad : List Bool :=
  [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, false]

/-- `00100` -/
def tB : List Bool := [false, false, true, false, false]

/-- `00111111100` -/
def g0 : List Bool := [false, false, true, true, true, true, true, true, true, false, false]

/-- `00111110` -/
def g1 : List Bool := [false, true, true, true, true, true, false, false]

/-- `0011100000` -/
def g2 : List Bool := [false, false, false, false, false, true, true, true, false, false]

/-- `001000111100` -/
def g3 : List Bool := [false, false, true, true, true, true, false, false, false, true, false, false]

/-- `001000110` -/
def g4 : List Bool := [false, true, true, false, false, false, true, false, false]

/-- `00100000000` -/
def g5 : List Bool := [false, false, false, false, false, false, false, false, true, false, false]

/-- The cycler's frontier words. -/
def cores : List (List Bool) := [cf0, cf1, cf2, cf3, cf4, cf5, cf6, cf7, cf8, cf9]

/-- The tails. -/
def blocks : List (List Bool) := [tB, g0, g1, g2, g3, g4, g5]

/-- `pfAux n w`: `w` is some tails, then a cycler word, then anything (fuel `n`). -/
def pfAux : Nat → List Bool → Bool
  | 0, _ => false
  | n + 1, w => cores.any (fun c => c.isPrefixOf w) ||
      blocks.any (fun b => b.isPrefixOf w && pfAux n (w.drop b.length))

/-- A frontier word of the cycler family. -/
def pf (w : List Bool) : Bool := pfAux w.length w

theorem pfAux_succ (n : Nat) (w : List Bool) :
    pfAux (n + 1) w = (cores.any (fun c => c.isPrefixOf w) ||
      blocks.any (fun b => b.isPrefixOf w && pfAux n (w.drop b.length))) := rfl

theorem isPrefixOf_append : ∀ (c u : List Bool), c.isPrefixOf (c ++ u) = true
  | [], _ => rfl
  | a :: c, u => by simp [isPrefixOf_append c u]

theorem eq_append_of_isPrefixOf : ∀ (c w : List Bool), c.isPrefixOf w = true → w = c ++ w.drop c.length
  | [], _, _ => rfl
  | _ :: _, [], h => by simp [List.isPrefixOf] at h
  | a :: c, b :: w, h => by
    simp only [List.isPrefixOf, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    simp only [List.cons_append, List.length_cons, List.drop_succ_cons]
    exact congrArg (a :: ·) (eq_append_of_isPrefixOf c w h)

theorem cores_pos : ∀ c ∈ cores, 0 < c.length := by decide
theorem blocks_pos : ∀ b ∈ blocks, 0 < b.length := by decide

theorem pfAux_mono : ∀ (n : Nat) (w : List Bool), pfAux n w = true → pfAux (n + 1) w = true
  | 0, _, h => by simp [pfAux] at h
  | n + 1, w, h => by
    rw [pfAux_succ n w] at h
    rw [pfAux_succ (n + 1) w]
    simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h ⊢
    rcases h with h | ⟨b, hb, hp, hn⟩
    · exact Or.inl h
    · exact Or.inr ⟨b, hb, hp, pfAux_mono n _ hn⟩

theorem pfAux_le {n n' : Nat} {w : List Bool} (h : pfAux n w = true) (hn : n ≤ n') :
    pfAux n' w = true := by
  induction hn with
  | refl => exact h
  | step _ ih => exact pfAux_mono _ _ ih

/-- Fuel past the length changes nothing. -/
theorem pfAux_length : ∀ (n : Nat) (w : List Bool), pfAux n w = true → pf w = true
  | 0, _, h => by simp [pfAux] at h
  | n + 1, w, h => by
    rw [pfAux_succ n w] at h
    simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h
    rcases h with ⟨c, hc, hp⟩ | ⟨b, hb, hp, hn⟩
    · have hw := eq_append_of_isPrefixOf c w hp
      have hl : 0 < w.length := by
        rw [hw, List.length_append]; have := cores_pos c hc; omega
      obtain ⟨k, hk⟩ : ∃ k, w.length = k + 1 := ⟨w.length - 1, by omega⟩
      simp only [pf, hk, pfAux_succ, Bool.or_eq_true, List.any_eq_true]
      exact Or.inl ⟨c, hc, hp⟩
    · have hw := eq_append_of_isPrefixOf b w hp
      have hv := pfAux_length n _ hn
      have hbl := blocks_pos b hb
      have hl : w.length = b.length + (w.drop b.length).length := by
        conv => lhs; rw [hw]
        rw [List.length_append]
      obtain ⟨k, hk⟩ : ∃ k, w.length = k + 1 := ⟨w.length - 1, by omega⟩
      simp only [pf, hk, pfAux_succ, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true]
      exact Or.inr ⟨b, hb, hp, pfAux_le hv (by omega)⟩

theorem pf_core {c : List Bool} (hc : c ∈ cores) (u : List Bool) : pf (c ++ u) = true := by
  obtain ⟨k, hk⟩ : ∃ k, (c ++ u).length = k + 1 :=
    ⟨(c ++ u).length - 1, by rw [List.length_append]; have := cores_pos c hc; omega⟩
  simp only [pf, hk, pfAux_succ, Bool.or_eq_true, List.any_eq_true]
  exact Or.inl ⟨c, hc, isPrefixOf_append c u⟩

theorem pf_block {b : List Bool} (hb : b ∈ blocks) {v : List Bool} (hv : pf v = true) :
    pf (b ++ v) = true := by
  have hbl := blocks_pos b hb
  obtain ⟨k, hk⟩ : ∃ k, (b ++ v).length = k + 1 :=
    ⟨(b ++ v).length - 1, by rw [List.length_append]; omega⟩
  simp only [pf, hk, pfAux_succ, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true]
  refine Or.inr ⟨b, hb, isPrefixOf_append b v, ?_⟩
  rw [List.drop_left]
  exact pfAux_le hv (by rw [List.length_append] at hk; omega)

theorem pf_cases {w : List Bool} (h : pf w = true) :
    (∃ c ∈ cores, ∃ u, w = c ++ u) ∨ (∃ b ∈ blocks, ∃ v, w = b ++ v ∧ pf v = true) := by
  unfold pf at h
  cases hw : w.length with
  | zero => rw [hw] at h; simp [pfAux] at h
  | succ n =>
    rw [hw, pfAux_succ] at h
    simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h
    rcases h with ⟨c, hc, hp⟩ | ⟨b, hb, hp, hn⟩
    · exact Or.inl ⟨c, hc, _, eq_append_of_isPrefixOf c w hp⟩
    · exact Or.inr ⟨b, hb, _, eq_append_of_isPrefixOf b w hp, pfAux_length n _ hn⟩

/-! ## The decider's stopping set

Halted, in the rank's closed set, or a frontier visit on a word of the cycler family. -/

/-- A frontier visit on a word of the cycler family. -/
def pfCfg (q : Fin 4) (t : Tape 2) : Bool :=
  q == sD && t.head == O && t.right.all (· == O) && pf (ofTp t.left)

/-- The stopping set. -/
def N (q : Fin 4) (t : Tape 2) : Bool := machineClosed.inN q t || pfCfg q t

/-- The run from `c` halts or enters `N`. -/
abbrev StopR (c : Config 4 2) : Prop := Rank.Reaches machine (stopAt N) c

theorem stop_of_rch {c c' : Config 4 2} (h : Rch c c') (h' : StopR c') : StopR c :=
  Rank.reaches_of_reaches h h'

theorem stop_of_halts {c : Config 4 2} (h : Halts machine c) : StopR c :=
  reaches_stop_of_halts N machine c h

theorem stop_of_N {q : Fin 4} {t : Tape 2} (h : N q t = true) : StopR (.running q t) := ⟨0, h⟩

/-- `A` on a blank with only blanks to its left is in the closed set. -/
theorem closed0 (R : List (Fin 2)) : StopR (Ar [] R) := by
  refine stop_of_N ?_
  have hwf := Mitm.wellFormed_of_check machineClosed_check
  obtain ⟨_, hR, _, hdR, _, _⟩ := machineClosed.wellFormed_spec 2 hwf
  have hr : machineClosed.classR R < 5 := machineClosed.classR_lt hR hdR R
  have key : ∀ b : Fin 5, machineClosed.nonhalt 0 0 0 b.val = true := by decide +kernel
  show (machineClosed.inN sA ⟨[], O, R⟩ || pfCfg sA ⟨[], O, R⟩) = true
  rw [Bool.or_eq_true]
  exact Or.inl (key ⟨_, hr⟩)

theorem closed1 (R : List (Fin 2)) : StopR (Ar [I] R) :=
  stop_of_rch (rch_run 3 rfl) (closed0 (O :: I :: O :: R))

theorem closed2 (R : List (Fin 2)) : StopR (Ar [I, O] R) :=
  stop_of_rch (rch_run 3 rfl) (closed0 (O :: I :: O :: R))

/-! ## The bridge

Each rule of `fg` is a fixed handful of steps of the machine, with the half-tape right of the
word untouched and the nested calls run on the same tape. -/

/-- A run of `fg` is a run of the machine, whatever lies right of the word. -/
theorem bridge : ∀ (n : Nat) (b : Bool) (w : List Bool) (R : List (Fin 2)),
    (∀ c, fg n b w = .word c → Rch (st b w R) (Dc (tp c) R)) ∧
      (fg n b w = .stop → StopR (st b w R))
  | 0, _, _, _ => ⟨fun _ h => by simp [fg] at h, fun h => by simp [fg] at h⟩
  | n + 1, true, false :: w, R =>
    have ih := bridge n false w (O :: I :: R)
    map_case (fun c h => rch_trans (ih.1 c h) (sw0 _ _)) (fun h => ih.2 h)
  | n + 1, true, true :: true :: w, R =>
    have ih := bridge n false w (O :: I :: I :: R)
    map_case
      (fun c h => rch_trans (turn _ _) (rch_trans (back _ _ rfl)
        (rch_trans (ih.1 c h) (rch_trans (sw0 _ _) (sw1 _ _)))))
      (fun h => stop_of_rch (turn _ _) (stop_of_rch (back _ _ rfl) (ih.2 h)))
  | n + 1, true, true :: false :: false :: w, R => by
    have ih := bridge n true w (O :: O :: I :: R)
    have e : fg (n + 1) true (true :: false :: false :: w) =
        (match fg n true w with
         | .word c => (fg n true c).map (true :: ·)
         | .stop => .stop
         | .fuel => .fuel) := rfl
    rw [e]
    cases h : fg n true w with
    | word c =>
      have ih' := bridge n true c (I :: R)
      have h1 : Rch (st true (true :: false :: false :: w) R) (st true c (I :: R)) :=
        rch_trans (walk_b _ _) (rch_trans (ih.1 c h) (back _ _ rfl))
      exact map_case (fun d hd => rch_trans h1 (rch_trans (ih'.1 d hd) (sw1 _ _)))
        (fun hd => stop_of_rch h1 (ih'.2 hd))
    | stop =>
      exact ⟨fun _ h' => by simp at h', fun _ => stop_of_rch (walk_b _ _) (ih.2 h)⟩
    | fuel => exact ⟨fun _ h' => by simp at h', fun h' => by simp at h'⟩
  | n + 1, true, true :: false :: true :: w, R =>
    ⟨fun _ h => by simp [fg] at h, fun _ => stop_of_halts (halt_w _ _)⟩
  | n + 1, true, [], R => ⟨fun _ h => by simp [fg] at h, fun _ => closed0 _⟩
  | n + 1, true, [true], R => ⟨fun _ h => by simp [fg] at h, fun _ => closed1 _⟩
  | n + 1, true, [true, false], R => ⟨fun _ h => by simp [fg] at h, fun _ => closed2 _⟩
  | n + 1, false, false :: w, R =>
    have ih := bridge n false w (I :: R)
    map_case (fun c h => rch_trans (walk_a _ _) (rch_trans (ih.1 c h) (sw1 _ _)))
      (fun h => stop_of_rch (walk_a _ _) (ih.2 h))
  | n + 1, false, true :: true :: w, R =>
    ⟨fun c h => by
      simp only [fg, Res.word.injEq] at h
      subst h
      exact rch_trans (walk_a _ _) (rch_trans (turn _ _) (sw0 _ _)),
     fun h => by simp [fg] at h⟩
  | n + 1, false, true :: false :: false :: w, R =>
    have ih := bridge n true w (O :: I :: R)
    map_case
      (fun c h => rch_trans (walk_a _ _) (rch_trans (walk_b _ _)
        (rch_trans (ih.1 c h) (sw0 _ _))))
      (fun h => stop_of_rch (walk_a _ _) (stop_of_rch (walk_b _ _) (ih.2 h)))
  | n + 1, false, true :: false :: true :: w, R =>
    ⟨fun _ h => by simp [fg] at h, fun _ => stop_of_rch (walk_a _ _) (stop_of_halts (halt_w _ _))⟩
  | n + 1, false, [], R =>
    ⟨fun _ h => by simp [fg] at h, fun _ => stop_of_rch (walk_a _ _) (closed0 _)⟩
  | n + 1, false, [true], R =>
    ⟨fun _ h => by simp [fg] at h, fun _ => stop_of_rch (walk_a _ _) (closed1 _)⟩
  | n + 1, false, [true, false], R =>
    ⟨fun _ h => by simp [fg] at h, fun _ => stop_of_rch (walk_a _ _) (closed2 _)⟩

/-! ## The cycler family never halts -/

theorem fg_cf0 (u : List Bool) : fg 11 true (cf0 ++ u) = .word (cf1 ++ u) := rfl
theorem fg_cf1 (u : List Bool) : fg 11 true (cf1 ++ u) = .word (cf2 ++ u) := rfl
theorem fg_cf2 (u : List Bool) : fg 16 true (cf2 ++ u) = .word (cf3 ++ u) := rfl
theorem fg_cf3 (u : List Bool) : fg 4 true (cf3 ++ u) = .word (cf4 ++ u) := rfl
theorem fg_cf4 (u : List Bool) : fg 19 true (cf4 ++ u) = .word (cf5 ++ u) := rfl
theorem fg_cf5 (u : List Bool) : fg 9 true (cf5 ++ u) = .word (cf6 ++ u) := rfl
theorem fg_cf6 (u : List Bool) : fg 16 true (cf6 ++ u) = .word (cf7 ++ u) := rfl
theorem fg_cf7 (u : List Bool) : fg 15 true (cf7 ++ u) = .word (cf8 ++ u) := rfl
theorem fg_cf8 (u : List Bool) : fg 4 true (cf8 ++ u) = .word (cf9 ++ u) := rfl
theorem fg_cf9 (u : List Bool) : fg 33 true (cf9 ++ u) = .word (cf0 ++ (pad ++ u)) := rfl

theorem fg_g0 (v : List Bool) : fg 3 true (g0 ++ v) = .word (tB ++ (g1 ++ v)) := rfl
theorem fg_g1 (v : List Bool) : fg 2 true (g1 ++ v) = .word (g2 ++ v) := rfl
theorem fg_g2 (v : List Bool) : fg 6 true (g2 ++ v) = .word (g3 ++ v) := rfl
theorem fg_g3 (v : List Bool) : fg 3 true (g3 ++ v) = .word (tB ++ (g4 ++ v)) := rfl
theorem fg_g4 (v : List Bool) : fg 2 true (g4 ++ v) = .word (g5 ++ v) := rfl

theorem fg_tB (n : Nat) (v : List Bool) :
    fg (n + 3) true (tB ++ v) = (fg n true v).map (tB ++ ·) := by
  show (((fg n true v).map _).map _).map _ = _
  cases fg n true v <;> rfl

theorem fg_g5 (n : Nat) (v : List Bool) :
    fg (n + 9) true (g5 ++ v) = (fg n true v).map (g0 ++ ·) := by
  show ((((((((((fg n true v).map _).map _).map _).map _).map _).map _).map _).map _).map _) = _
  cases fg n true v <;> rfl

theorem mem_cores : cf0 ∈ cores ∧ cf1 ∈ cores ∧ cf2 ∈ cores ∧ cf3 ∈ cores ∧ cf4 ∈ cores ∧
    cf5 ∈ cores ∧ cf6 ∈ cores ∧ cf7 ∈ cores ∧ cf8 ∈ cores ∧ cf9 ∈ cores := by decide

theorem mem_blocks : tB ∈ blocks ∧ g0 ∈ blocks ∧ g1 ∈ blocks ∧ g2 ∈ blocks ∧ g3 ∈ blocks ∧
    g4 ∈ blocks ∧ g5 ∈ blocks := by decide

/-- The frontier map takes a word of the cycler family to another. -/
theorem pf_step : ∀ (w : List Bool), pf w = true → ∃ n c, fg n true w = .word c ∧ pf c = true := by
  intro w
  induction w using (measure List.length).wf.induction with
  | h w ih =>
  intro hw
  obtain ⟨m0, m1, m2, m3, m4, m5, m6, m7, m8, m9⟩ := mem_cores
  obtain ⟨mt, n0, n1, n2, n3, n4, n5⟩ := mem_blocks
  rcases pf_cases hw with ⟨c, hc, u, rfl⟩ | ⟨b, hb, v, rfl, hv⟩
  · simp only [cores, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨_, _, fg_cf0 u, pf_core m1 u⟩
    · exact ⟨_, _, fg_cf1 u, pf_core m2 u⟩
    · exact ⟨_, _, fg_cf2 u, pf_core m3 u⟩
    · exact ⟨_, _, fg_cf3 u, pf_core m4 u⟩
    · exact ⟨_, _, fg_cf4 u, pf_core m5 u⟩
    · exact ⟨_, _, fg_cf5 u, pf_core m6 u⟩
    · exact ⟨_, _, fg_cf6 u, pf_core m7 u⟩
    · exact ⟨_, _, fg_cf7 u, pf_core m8 u⟩
    · exact ⟨_, _, fg_cf8 u, pf_core m9 u⟩
    · exact ⟨_, _, fg_cf9 u, pf_core m0 _⟩
  · have hlt : v.length < (b ++ v).length := by
      rw [List.length_append]; have := blocks_pos b hb; omega
    simp only [blocks, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · obtain ⟨n, c, hn, hc⟩ := ih v hlt hv
      exact ⟨n + 3, _, by rw [fg_tB, hn]; rfl, pf_block mt hc⟩
    · exact ⟨_, _, fg_g0 v, pf_block mt (pf_block n1 hv)⟩
    · exact ⟨_, _, fg_g1 v, pf_block n2 hv⟩
    · exact ⟨_, _, fg_g2 v, pf_block n3 hv⟩
    · exact ⟨_, _, fg_g3 v, pf_block mt (pf_block n4 hv)⟩
    · exact ⟨_, _, fg_g4 v, pf_block n5 hv⟩
    · obtain ⟨n, c, hn, hc⟩ := ih v hlt hv
      exact ⟨n + 9, _, by rw [fg_g5, hn]; rfl, pf_block n0 hc⟩

/-- From a frontier visit on a word of the cycler family the machine makes at least one step to
    another; so it never halts. -/
theorem pf_nonhalt : ∀ (K : Nat) (w : List Bool) (j : Nat), pf w = true →
    (run machine K (Dc (tp w) (zeros j))).isHalted = false := by
  intro K
  induction K using Nat.strongRecOn with
  | ind K ih =>
  intro w j hw
  obtain ⟨n, c, hn, hc⟩ := pf_step w hw
  obtain ⟨a, ha⟩ := (bridge n true w (zeros (j - 2))).1 c hn
  have hrun : run machine (3 + a) (Dc (tp w) (zeros j)) = Dc (tp c) (zeros (j - 2)) := by
    rw [run_add]
    obtain ⟨k3, h3⟩ := front (tp w) j
    have : run machine 3 (Dc (tp w) (zeros j)) = Ar (tp w) (O :: I :: zeros (j - 2)) := by
      match j with
      | 0 => cases w <;> rfl
      | 1 => cases w <;> rfl
      | j + 2 => cases w <;> rfl
    rw [this]
    exact ha
  by_cases hK : 3 + a ≤ K
  · have e : K = (3 + a) + (K - (3 + a)) := by omega
    rw [e, run_add, hrun]
    exact ih _ (by omega) c _ hc
  · cases hk : run machine K (Dc (tp w) (zeros j)) with
    | running q t => rfl
    | halted t =>
      have e : 3 + a = K + (3 + a - K) := by omega
      rw [e, run_add, hk, run_halted] at hrun
      simp [Dc] at hrun

/-! ## What is left: every frontier orbit stops -/

/-- The frontier orbit of `w` stops: an iterate of the frontier map halts or leaves the word on
    the left, or lands on a word of the cycler family. -/
inductive Stops : List Bool → Prop
  | halt {n : Nat} {w : List Bool} : fg n true w = .stop → Stops w
  | cycle {n : Nat} {w c : List Bool} : fg n true w = .word c → pf c = true → Stops w
  | next {n : Nat} {w c : List Bool} : fg n true w = .word c → Stops c → Stops w

theorem hd0_zeros : ∀ j : Nat, hd0 (zeros j) = O
  | 0 => rfl
  | _ + 1 => rfl

theorem all_zeros : ∀ j : Nat, (zeros j).all (· == O) = true
  | 0 => rfl
  | j + 1 => by
    show (O == O && (zeros j).all (· == O)) = true
    rw [all_zeros j]
    rfl

theorem eq_zeros_of_all : ∀ r : List (Fin 2), r.all (· == O) = true → r = zeros r.length
  | [], _ => rfl
  | x :: r, h => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    exact congrArg (O :: ·) (eq_zeros_of_all r (by simpa using h))

theorem exists_tp : ∀ l : List (Fin 2), ∃ w, tp w = l := fun l => ⟨ofTp l, tp_ofTp l⟩

/-- A frontier visit on a word of the cycler family is in the stopping set. -/
theorem stop_pf (c : List Bool) (j : Nat) (hc : pf c = true) : StopR (Dc (tp c) (zeros j)) := by
  refine stop_of_N (q := sD) (t := ⟨tp c, hd0 (zeros j), (zeros j).tail⟩) ?_
  have h1 : ((zeros j).tail).all (· == O) = true := by
    cases j with
    | zero => rfl
    | succ j => exact all_zeros j
  show (machineClosed.inN _ _ || ((sD == sD && hd0 (zeros j) == O) && _ && pf (ofTp (tp c)))) = true
  rw [hd0_zeros, ofTp_tp, hc, h1]
  cases machineClosed.inN sD ⟨tp c, O, (zeros j).tail⟩ <;> rfl

theorem stopR_of_stops {w : List Bool} (h : Stops w) :
    ∀ j, StopR (Ar (tp w) (O :: I :: zeros j)) := by
  induction h with
  | halt hn => exact fun j => (bridge _ true _ (zeros j)).2 hn
  | cycle hn hc => exact fun j => stop_of_rch ((bridge _ true _ (zeros j)).1 _ hn) (stop_pf _ j hc)
  | next hn _ ih =>
    exact fun j => stop_of_rch ((bridge _ true _ (zeros j)).1 _ hn) (stop_of_rch (front _ j) (ih _))

/-- The walk entering `w 0` from the right, with blanks beyond, stops. -/
theorem stop_g (hS : ∀ w, Stops w) (w : List Bool) (R : List (Fin 2))
    (hR : ∀ c, Rch (Dc (tp c) R) (Ar (tp c) (O :: I :: zeros (R.length - 2))) ∨
      StopR (Dc (tp c) R)) :
    StopR (Ar (O :: tp w) R) := by
  have hn := fg_total (w.length + 1) false w (Nat.lt_succ_self _)
  have hb := bridge (w.length + 1) false w R
  cases h : fg (w.length + 1) false w with
  | word c =>
    refine stop_of_rch (hb.1 c h) ?_
    rcases hR c with hr | hr
    · exact stop_of_rch hr (stopR_of_stops (hS c) _)
    · exact hr
  | stop => exact hb.2 h
  | fuel => exact absurd h hn

theorem front' (c : List Bool) (j : Nat) :
    Rch (Dc (tp c) (zeros j)) (Ar (tp c) (O :: I :: zeros ((zeros j).length - 2))) := by
  rw [List.length_replicate]
  exact front _ j

/-- Every configuration on a blank with only blanks to its right halts or enters the stopping
    set, given that every frontier orbit stops. -/
theorem frontier (hS : ∀ w, Stops w) (q : Fin 4) (w : List Bool) (j : Nat) :
    StopR (.running q ⟨tp w, O, zeros j⟩) := by
  match q with
  | ⟨0, _⟩ =>
    exact stop_g hS w (zeros j) (fun c => Or.inl (front' c j))
  | ⟨1, _⟩ =>
    match w with
    | [] => exact stop_of_rch (rch_run 2 rfl) (closed0 _)
    | true :: w => exact stop_of_halts ⟨2, by cases w <;> rfl⟩
    | false :: w =>
      exact stop_of_rch (rch_run 2 (by cases w <;> rfl)) (stopR_of_stops (hS w) j)
  | ⟨2, _⟩ =>
    refine stop_of_rch (c' := Ar (tp w) (zeros (j + 1))) (rch_run 1 (by cases w <;> rfl)) ?_
    match w with
    | [] => exact closed0 _
    | [true] => exact closed1 _
    | [true, false] => exact closed2 _
    | true :: false :: true :: w => exact stop_of_halts (halt_w _ _)
    | false :: w => exact stop_g hS w (zeros (j + 1)) (fun c => Or.inl (front' c (j + 1)))
    | true :: true :: w =>
      refine stop_of_rch (turn _ _) (stop_of_rch (back _ (zeros (j + 1)) rfl) ?_)
      refine stop_g hS w _ (fun c => Or.inr ?_)
      exact stop_of_rch (sw0 _ _) (stop_of_rch (front (tp (false :: false :: c)) j)
        (stopR_of_stops (hS (false :: false :: c)) _))
    | true :: false :: false :: w =>
      exact stop_of_rch (walk_b _ _) (stopR_of_stops (hS w) (j + 2))
  | ⟨3, _⟩ =>
    exact stop_of_rch (front (tp w) (j + 1)) (stopR_of_stops (hS w) _)

/-! ## The decider -/

/-- The right half-tapes of class 0 are the blank ones. -/
theorem blank_of_classR : ∀ R : List (Fin 2), machineClosed.classR R = 0 → R = zeros R.length
  | [], _ => rfl
  | x :: R, h => by
    have hwf := Mitm.wellFormed_of_check machineClosed_check
    obtain ⟨_, hR, _, hdR, _, _⟩ := machineClosed.wellFormed_spec 2 hwf
    have hr : machineClosed.classR R < 5 := machineClosed.classR_lt hR hdR R
    have key : ∀ (b : Fin 5) (x : Fin 2), machineClosed.dR b.val x.val = 0 → b.val = 0 ∧ x = O := by
      decide +kernel
    obtain ⟨hb, hx⟩ := key ⟨_, hr⟩ x h
    subst hx
    exact congrArg (O :: ·) (blank_of_classR R hb)

/-- The classes `machineExempt` marks: a blank under the head, the right half-tape of
    class 0. -/
theorem machineExempt_spec : ∀ (a : Fin 6) (q : Fin 4) (s : Fin 2) (b : Fin 5),
    machineExempt a.val q.val s.val b.val = true → s = O ∧ b.val = 0 := by
  decide +kernel

theorem exempt_stops (hS : ∀ w, Stops w) (q : Fin 4) (t : Tape 2)
    (hin : (machineClosed.mark machineExempt).inN q t = true) : StopR (.running q t) := by
  rw [Mitm.mark_inN] at hin
  have hwf := Mitm.wellFormed_of_check machineClosed_check
  obtain ⟨hL, hR, hdL, hdR, _, _⟩ := machineClosed.wellFormed_spec 2 hwf
  have hl : machineClosed.classL t.left < 6 := machineClosed.classL_lt hL hdL t.left
  have hr : machineClosed.classR t.right < 5 := machineClosed.classR_lt hR hdR t.right
  obtain ⟨hs, hb⟩ := machineExempt_spec ⟨_, hl⟩ q t.head ⟨_, hr⟩ hin
  cases t with
  | mk l hd r =>
    have hs' : hd = O := hs
    subst hs'
    have e : (⟨l, O, r⟩ : Tape 2) = ⟨l, O, zeros r.length⟩ :=
      congrArg (Tape.mk l O) (blank_of_classR r hb)
    rw [e]
    obtain ⟨w, rfl⟩ := exists_tp l
    exact frontier hS q w r.length

/-- Every run halts or enters the stopping set, given that every frontier orbit stops. -/
theorem reaches_all (hS : ∀ w, Stops w) (c : Config 4 2) : StopR c := by
  have hwf : (machineClosed.exempt machineExempt).wellFormed 2 = true := by
    have hA := machineClosed_check
    simp only [Mitm.check, Bool.and_eq_true] at hA
    exact hA.1.1
  refine Rank.reaches_of_exempt hwf machineRank_check (stopAt N) (fun _ => rfl) ?_ c
  intro q t hin
  rw [Mitm.exempt_inN] at hin
  cases h : machineClosed.inN q t with
  | true => exact stop_of_N (by simp [N, h])
  | false =>
    rw [h, Bool.false_or] at hin
    exact exempt_stops hS q t hin

/-- Nothing in the stopping set halts. -/
theorem N_nonhalt (q : Fin 4) (t : Tape 2) (h : N q t = true) : ¬ HaltsFrom machine q t := by
  simp only [N, Bool.or_eq_true] at h
  rcases h with h | h
  · exact machineClosed.not_halts_of_check machine machineClosed_check q t h
  · simp only [pfCfg, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨rfl, hh⟩, hr⟩, hp⟩ := h
    cases t with
    | mk l hd r =>
      simp only at hh hr hp
      subst hh
      rintro ⟨K, hK⟩
      have e : (Config.running sD ⟨l, O, r⟩ : Config 4 2) = Dc (tp (ofTp l)) (zeros (r.length + 1)) := by
        rw [tp_ofTp]
        show _ = Config.running sD ⟨l, hd0 (O :: zeros r.length), zeros r.length⟩
        rw [← eq_zeros_of_all r hr]
        rfl
      rw [e, pf_nonhalt K _ _ hp] at hK
      exact Bool.false_ne_true hK

/-- Run `machine` until it halts or enters the stopping set. Its termination is the
    hypothesis that every frontier orbit stops. -/
def decider (hS : ∀ w, Stops w) : Fin 4 → Tape 2 → Bool :=
  decideByStop machine N (reaches_all hS)

/-- If every frontier orbit stops, `1LA0LB_1LC0RD_0LA---_0RB1RD` halts from a configuration
    exactly when `decider` says so. -/
theorem decided_table (hS : ∀ w, Stops w) : MachineDecidedBy machine (decider hS) :=
  machineDecidedBy_of_stop N_nonhalt (reaches_all hS)

/-- `machine` is the table of code 3,757,614,821, the hole's code in
    `decidability/data/4x2-holes.tsv`. -/
theorem code_eq : machine.code = 3757614821 := by decide +kernel

/-- The same theorem for the machine of the hole's code. -/
theorem decided_of_stops (hS : ∀ w, Stops w) :
    MachineDecidedBy (TM.ofCode 4 2 3757614821) (decider hS) := by
  rw [← code_eq, TM.ofCode_code]
  exact decided_table hS

end Decidability.M4N2.Counters.NestedAT2
