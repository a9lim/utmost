import Utmost.Exempt
import Utmost.Blanks
import Utmost.Cell

/-!
# `0LA1LB_1RC0LC_0LA0RD_1RB---`: a bouncer that eats garbage, its left frontier exempt

A hole of `(4, 2)` (`decidability/data/4x2-holes.tsv`, code 673,270,244), the first of the
bouncers2 lane's six (`decidability/targets/4x2-bouncers2.md`, section 1). `A`: 0 → 0LA,
1 → 1LB. `B`: 0 → 1RC, 1 → 0LC. `C`: 0 → 0LA, 1 → 0RD. `D`: 0 → 1RB, 1 halts.

**The reduction.** With the left frontier exempt (`ABCD:[0].*`: the head on a blank with only
blanks to its left) the rank search finds a rank of seven levels over the learnt closed set.
The definitions from `machine` to `machine_decided_of_exempt` are the output of

```bash
cargo run --release -- rank '0LA1LB_1RC0LC_0LA0RD_1RB---' --sweep --exempt 'ABCD:[0].*' --lean machine
```

unchanged. The rest proves that every frontier configuration halts or enters the closed set
(`exempt_reaches`).

**One bounce.** From `B` at the frontier, `B` writes 1 and a right sweep starts in `C`. It reads
the tape as blocks `1 0 1^j 0` (`C` reads 1, `D` reads 0, `B` reads `1^j 0`, each 1 a slip that
clears the cell behind it) and stops at a block start that reads `0` (a turn) or `11` (`D` reads
1 and halts). The left sweep back rewrites each block, in its own cells, to `0^(j+2) 1`, and `B`
meets the frontier one cell further left. In the gaps between the 1s of `1 0^a₁ 1 0^a₂ 1 … 1`
(`tow`), a bounce is `sw 0`: a gap 2 passes, a gap `a ≥ 3` leaves `2, a - 2` and turns, a gap 1
followed by `j - 1` zero gaps and a gap `a'` becomes `j + 2`, and goes on if `a' = 1` or turns
leaving `a' - 1`; a zero gap at a block start halts.

**Termination.** No bounce creates a zero gap (a `11`), and a tape with none is in the closed
set. So the measure is lexicographic: the number of zero gaps (`cnt0`), then `mu`, which skips
the leading gaps 2 and counts twice the cells up to the first zero gap, plus 3 when the first
gap left is a 1 (`mu_sw`). `D` at the frontier sweeps once and comes back to the frontier in
`A` or `C`, which the closed set holds.
-/

namespace Decidability.M4N2.Bouncers.B1

/-- Standard-format TM (4, 2): `0LA1LB_1RC0LC_0LA0RD_1RB---` -/
def machine : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .step ⟨0, by omega⟩ .L ⟨0, by omega⟩
  | 0, 1 => .step ⟨1, by omega⟩ .L ⟨1, by omega⟩
  | 1, 0 => .step ⟨1, by omega⟩ .R ⟨2, by omega⟩
  | 1, 1 => .step ⟨0, by omega⟩ .L ⟨2, by omega⟩
  | 2, 0 => .step ⟨0, by omega⟩ .L ⟨0, by omega⟩
  | 2, 1 => .step ⟨0, by omega⟩ .R ⟨3, by omega⟩
  | 3, 0 => .step ⟨1, by omega⟩ .R ⟨1, by omega⟩
  | 3, 1 => .halt
  | _, _ => .halt

def machineClosed : Utmost.Mitm :=
  Utmost.Mitm.ofTables 4 2 15 6
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 2, 10, 11, 1, 12, 7, 8, 9, 13, 14, 13, 7, 11, 1, 8, 9, 4, 5, 12, 7]
    [0, 1, 0, 2, 3, 4, 4, 5, 4, 4, 2, 4]
    0x72431e30c30072638eb2630072430eb24300727ffeb27f0072471e30c70072471e30470072430eb2430072431e30c300727ffeb27f0072471eb2470072430eb24300727f1e30ff0072638eb2630072471ebfc700727ffeb27f

theorem machineClosed_check : machineClosed.check machine = true := by decide +kernel

/-- The configurations exempted from the rank: `ABCD:[0].*`. -/
def machineExempt : Nat → Nat → Nat → Nat → Bool :=
  Utmost.Mitm.marksOfBits 4 2 6 0x3f03f03f03f

def machineRank : List Utmost.Level := [
  .ofPacked 4 2 15 6 1 4 0x1 0x1 0x111111111111111111111111111111 0x111111111111 0x88a0001606106666006670000679007667007667000000006660001606100676000677000609007607a00667000000006660001606108676006677000609007607a08667000000004430001404100000000000000609007607a000000000000088a00016061066600066700006790076670076600000000088a0001606108660006660000666007666908660000000006660001606108676006678000609007607a086670000000088a0001606108666006670000679007667008667000000004430001404100000000000000609007607a000000000000088a0001606108660006660000606007606808660000000006660001606108676006678000609007607a086670000000088a00014041000000066700006790055550000000000000066600016061006760006770006090076077006670000000088a000160610866000444000040200000000866000000000000000110110000000000000000000000000000000,
  .ofPacked 4 2 15 6 2 1 0x1 0x1 0xfb9b9b9bfbbf9bfb9bb79bfb9bb599 0xf91555d99999 0x10100111100dd00000700000150000110000000001110000203000101000100000f00000500000110000000001110000203000101001100000f00000500000110000000002100000102000000000000000f0000050000000000000000000000010100111000dd0000070000015000011000000000000000050f000550003110000111000111000550000000003110000203000101001100000f0000050000011000000000000000010100011100d500000700000950000110000000001100000102000000000000000f0000050000000000000000000000050f000550003110000101000101000550000000003110000203000101001100000f0000050000011000000000000000010100000000f500000f00000000000000000000003110000103000101000100000f0000050000011000000000000000050f00055000311000010000000000055000000000000000000000000000000000000000000000000000,
  .ofPacked 4 2 15 6 1 4 0x1 0x1 0x111111111111111111111111111111 0x111111111111 0x707007777000000000900000730000770000000009b70000701000505000300000e00000000000550000000007770000701000707007700000d00000000000770000000002100000103000000000000000e00000000000000000000000000000b0a005340000000000900000730000440000000000000000c0a000110002770000777000777000110000000000770000701000707007700000d00000000000770000000000000000808000784000000000900000110000770000000001100000103000000000000000e00000000000000000000000000000d01000110002780000b06000304000110000000000770000701000606006600000d00000000000660000000000000000101000000000000000900000000000000000000000c70000701000202000200000e00000000000220000000000000000d0100011000011000010000000000011000000000000000000000000000000000000000000000000000,
  .ofPacked 4 2 15 6 2 1 0x1 0x1 0xf931b911f199b99d31b93191311999 0x99d9d9d99999 0x707006666000000000000000f00000660000000000000000300000000000000000000000000000000000000007770000700000606006600000000000000000660000000000200000200000000000000000000000000000000000000000000000000000000000000000000000d00000000000000000000000000000000000670000666000666000000000000000770000700000606006600000000000000000660000000000000000000000c00000000000000000000000c6000000000330000020000000000000000000000000000000000000000000000000000000000070000000000000000000000000000033000030000000000000000000000000000000000000000000000030300000000000000000000000000000000000000000000030000000000000000000000000000000000000000000000000000000000063000020000000000000000000000000000000000000000000000000000000000000000,
  .ofPacked 4 2 15 6 1 3 0x1 0x1 0x9249249249249249249249 0x249249249 0xc201b6c00000000000c000360000000000014000000000000000000000000000000b6000c00030c06c00000000000036000000030001000000000000000000000000000000000000000000000000000000400000000000000000000000000c00036c00db0000000000036000c00030c06c00000000000036000000000000000030000000000000000036000000000001000000000000000000000000000000000000000000000000000000000000000000048000c0000000000000000000000000000000000041000000000000000000000000000000000140000000000000000000000000000000000000000000140002000000000000000000000000000000000000000000000000,
  .ofPacked 4 2 15 6 2 1 0x1 0x1 0xf319ff9991997f9599193399999999 0x951f1f1f9999 0x100001333000000000000000500000330000000000000000000000000000000000000000000000000000000000660000500000f0f005f00000000000000000ff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000700000333000111000000000000000690000500000f0f005f00000000000000000ff000000000000000000000090000000000000000000000069000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  .ofPacked 4 2 15 6 3 1 0x1 0x1 0x20f0783c1e0f0783c1e0f0783c1e0f0783c1e0f0783c1e0f0783c1e0f0783c1e0f31 0xa4d269349a4d269349a4d269391 0xa05028140a06028140a05028148241209048241209048241209040a05028140a06209048241209048241209048241000000000000000a05028140a06028140a05028148241209048241209048241209040a05028140a06209048241209048241209048241000000000000000a05028140a06028140a05028148241209048241209048241209040a05028140a06209048241209048241209048241000000000000000a05028140a06028140a05028148241209048241209048241209040a05028140a06209048241209048241209048241000000000000000a05028140a06028140a05028148241209048241209048241209040a05028140a06209048241209048241209048241000000000000000a05028140a06028140a05028148241209048241209048241209040a05028140a06209048241209048241209048241000000000000000a05028140a06028140a05028148241209048241209048241209040a05028140a06209048241209048241209048241000000000000000a05028140a06028140a05028148241209048241209048241209040a05028140a06209048241209048241209048241000000000000000a05028140a06028140a05028148241209048241209048241209040a05028140a06209048241209048241209048241000000000000000a05028140a06028140a05028148241209048241209048241209040a05028140a06209048241209048241209048241000000000000000a05028140a06028140a05028148241209048241209048241209040a05028140a06209048241209048241209048241000000000000000a05028140a06028140a05028148241209048241209048241209040a05028140a06209048241209048241209048241000000000000000a05028140a06028140a05028148241209048241209048241209040a05028140a06209048241209048241209048241000000000000000a05028140a06028140a05028148241209048241209048241209040a05028140a06209048241209048241209048241000000000000000a05028140a06028140a05028149048241209048209048241209040a05028140a06209048241209049048241209048]

theorem machineRank_check :
    Utmost.Rank.check (machineClosed.exempt machineExempt) machineRank machine = true := by decide +kernel

/-- Halting of `machine` from every state and finite tape is decided, by running it until it
    halts or enters the closed set, given that every configuration of `machineExempt` does one
    of the two. -/
theorem machine_decided_of_exempt
    (hE : ∀ q t, (machineClosed.mark machineExempt).inN q t = true →
      Utmost.Rank.Reaches machine (Utmost.Rank.settled machineClosed) (.running q t)) :
    Utmost.MachineDecidedBy machine
      (Utmost.Rank.decideOfReaches machineClosed machine
        (Utmost.Rank.reaches_of_check_exempt machineClosed_check machineRank_check hE)) :=
  Utmost.machineDecidedBy_of_rank_exempt machineClosed_check machineRank_check hE

open Utmost

abbrev Sym := Fin 2

/-- The head of a half-tape, blank beyond its end. -/
def hd0 (l : List Sym) : Sym := l.headD 0

theorem sym_cases (x : Sym) : x = 0 ∨ x = 1 := by
  revert x; decide

/-! ## Steps -/

/-- The run from `(q, t)` halts or enters the closed set. -/
def G (q : Fin 4) (t : Tape 2) : Prop :=
  Rank.Reaches machine (Rank.settled machineClosed) (.running q t)

/-- One step back. -/
theorem hs {q q' : Fin 4} {t t' : Tape 2} (hst : step machine (.running q t) = .running q' t')
    (h : G q' t') : G q t := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k + 1, ?_⟩
  show Rank.settled machineClosed (run machine k (step machine (.running q t))) = true
  rw [hst]
  exact hk

theorem g_marked {q : Fin 4} {t : Tape 2} (h : machineClosed.inN q t = true) : G q t := ⟨0, h⟩

/-- Tapes that hold the same cells. -/
theorem g_same {q : Fin 4} {t t' : Tape 2} (h : t.Same t') (h' : G q t') : G q t :=
  (Rank.reaches_settled_congr (Mitm.wellFormed_of_check machineClosed_check) machine
    (c := .running q t) (c' := .running q t') ⟨rfl, h⟩).2 h'

theorem step_A0 (l r : List Sym) :
    step machine (.running 0 ⟨l, 0, r⟩) = .running 0 ⟨l.tail, hd0 l, 0 :: r⟩ := by
  cases l <;> rfl

theorem step_A1 (l r : List Sym) :
    step machine (.running 0 ⟨l, 1, r⟩) = .running 1 ⟨l.tail, hd0 l, 1 :: r⟩ := by
  cases l <;> rfl

theorem step_B0 (l r : List Sym) :
    step machine (.running 1 ⟨l, 0, r⟩) = .running 2 ⟨1 :: l, hd0 r, r.tail⟩ := by
  cases r <;> rfl

theorem step_B1 (l r : List Sym) :
    step machine (.running 1 ⟨l, 1, r⟩) = .running 2 ⟨l.tail, hd0 l, 0 :: r⟩ := by
  cases l <;> rfl

theorem step_C0 (l r : List Sym) :
    step machine (.running 2 ⟨l, 0, r⟩) = .running 0 ⟨l.tail, hd0 l, 0 :: r⟩ := by
  cases l <;> rfl

theorem step_C1 (l r : List Sym) :
    step machine (.running 2 ⟨l, 1, r⟩) = .running 3 ⟨0 :: l, hd0 r, r.tail⟩ := by
  cases r <;> rfl

theorem step_D0 (l r : List Sym) :
    step machine (.running 3 ⟨l, 0, r⟩) = .running 1 ⟨1 :: l, hd0 r, r.tail⟩ := by
  cases r <;> rfl

theorem g_D1 (l r : List Sym) : G 3 ⟨l, 1, r⟩ := ⟨1, rfl⟩

/-! ## Sweeps

`Al l r`: `A` on the first cell of `l` (nearest first), `r` to its right, and so for `Bl`, `Cl`.
`Br l w`: `B` on the first cell of `w`, `l` to its left, and so for `Cr`, `Dr`. -/

def Al (l r : List Sym) : Prop := G 0 ⟨l.tail, hd0 l, r⟩
def Bl (l r : List Sym) : Prop := G 1 ⟨l.tail, hd0 l, r⟩
def Cl (l r : List Sym) : Prop := G 2 ⟨l.tail, hd0 l, r⟩
def Br (l w : List Sym) : Prop := G 1 ⟨l, hd0 w, w.tail⟩
def Cr (l w : List Sym) : Prop := G 2 ⟨l, hd0 w, w.tail⟩
def Dr (l w : List Sym) : Prop := G 3 ⟨l, hd0 w, w.tail⟩

theorem al0 (l r : List Sym) (h : Al l (0 :: r)) : Al (0 :: l) r := hs (step_A0 l r) h
theorem al1 (l r : List Sym) (h : Bl l (1 :: r)) : Al (1 :: l) r := hs (step_A1 l r) h
theorem bl1 (l r : List Sym) (h : Cl l (0 :: r)) : Bl (1 :: l) r := hs (step_B1 l r) h
theorem cl0 (l r : List Sym) (h : Al l (0 :: r)) : Cl (0 :: l) r := hs (step_C0 l r) h

theorem cr0 (l w : List Sym) (h : Al l (0 :: w)) : Cr l (0 :: w) := hs (step_C0 l w) h
theorem cr1 (l w : List Sym) (h : Dr (0 :: l) w) : Cr l (1 :: w) := hs (step_C1 l w) h
theorem dr0 (l w : List Sym) (h : Br (1 :: l) w) : Dr l (0 :: w) := hs (step_D0 l w) h
theorem dr1 (l w : List Sym) : Dr l (1 :: w) := g_D1 l w
theorem br0 (l w : List Sym) (h : Cr (1 :: l) w) : Br l (0 :: w) := hs (step_B0 l w) h

/-- `B` reads 1 in the right sweep: a slip. The cell behind it becomes 0, and `B` goes on. -/
theorem br1 (X w : List Sym) (h : Br (1 :: 0 :: X) w) : Br (1 :: X) (1 :: w) :=
  hs (step_B1 (1 :: X) w) (hs (step_C1 X (0 :: w)) (hs (step_D0 (0 :: X) w) h))

theorem rep_snoc (n : Nat) (a : Sym) (L : List Sym) :
    List.replicate n a ++ a :: L = a :: (List.replicate n a ++ L) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ, List.cons_append, ih]

/-- `A` passes over blanks. -/
theorem alz (l : List Sym) : ∀ (k : Nat) (r : List Sym),
    Al l (List.replicate k 0 ++ r) → Al (List.replicate k 0 ++ l) r
  | 0, _, h => h
  | k + 1, r, h => by
    apply al0
    apply alz l k (0 :: r)
    rw [rep_snoc]
    exact h

/-- The left sweep over one block: `0^(v+1) 1 1` becomes `0^(v+2) 1`. -/
theorem lblock (l r : List Sym) (v : Nat)
    (h : Al l (List.replicate (v + 2) 0 ++ 1 :: r)) :
    Al (1 :: 1 :: 0 :: (List.replicate v 0 ++ l)) r := by
  apply al1; apply bl1; apply cl0
  apply alz l v
  have e : List.replicate (v + 2) (0 : Sym) ++ 1 :: r =
      List.replicate v 0 ++ 0 :: 0 :: 1 :: r := by
    rw [rep_snoc, rep_snoc]; rfl
  rw [← e]
  exact h

/-! ## Blocks and gaps -/

/-- Blocks left by the right sweep, most recent first, a block `u` being `0^(u+1) 1 1` in tape
    order (the gap `u + 2` to come). -/
def rbs : List Nat → List Sym
  | [] => []
  | u :: acc => 1 :: 1 :: 0 :: (List.replicate u 0 ++ rbs acc)

/-- The same blocks after the left sweep, in tape order: `0^(u+2) 1` each. -/
def lfs : List Nat → List Sym
  | [] => []
  | u :: acc => lfs acc ++ (List.replicate (u + 2) 0 ++ [1])

/-- The left sweep over the blocks. -/
theorem lsweep (bot : List Sym) : ∀ (acc : List Nat) (R : List Sym),
    Al bot (lfs acc ++ R) → Al (rbs acc ++ bot) R
  | [], _, h => h
  | u :: acc, R, h => by
    show Al (1 :: 1 :: 0 :: (List.replicate u 0 ++ rbs acc ++ bot)) R
    rw [List.append_assoc]
    apply lblock
    apply lsweep bot acc
    have e : lfs (u :: acc) ++ R = lfs acc ++ (List.replicate (u + 2) 0 ++ 1 :: R) := by
      simp only [lfs, List.append_assoc, List.cons_append, List.nil_append]
    rw [← e]
    exact h

/-- The tape `1 0^a₁ 1 0^a₂ 1 … 1` of the gaps `a₁, a₂, …`. -/
def tow : List Nat → List Sym
  | [] => [1]
  | a :: g => 1 :: (List.replicate a 0 ++ tow g)

theorem tow_eq (g : List Nat) : tow g = 1 :: (tow g).tail := by
  cases g <;> rfl

/-- One bounce on the gaps. The first argument is the mode: `0` at a block start, `k + 1` with
    `B` in a block's run of 1s, `k` cells of the block cleared behind it. -/
def sw : Nat → List Nat → Option (List Nat)
  | 0, [] => some [2]
  | 0, 0 :: _ => none
  | 0, 1 :: g => sw 2 g
  | 0, 2 :: g => (sw 0 g).map (2 :: ·)
  | 0, (a + 3) :: g => some (2 :: (a + 1) :: g)
  | k + 1, [] => some [k + 2]
  | k + 1, 0 :: g => sw (k + 2) g
  | k + 1, 1 :: g => (sw 0 g).map ((k + 2) :: ·)
  | k + 1, (a + 2) :: g => some ((k + 2) :: (a + 1) :: g)

/-- The right sweep in mode `m` over the gaps `g`, with blocks `acc` behind it and `bot` beyond
    them. -/
def St (bot : List Sym) : Nat → List Nat → List Nat → Prop
  | 0, acc, g => Cr (rbs acc ++ bot) (tow g)
  | k + 1, acc, g => Br (1 :: (List.replicate k 0 ++ (rbs acc ++ bot))) (tow g)

theorem al_blank {bot R : List Sym} (h : Al bot R) : Al bot (R ++ [0]) :=
  g_same (t := ⟨bot.tail, hd0 bot, R ++ [0]⟩) (t' := ⟨bot.tail, hd0 bot, R⟩)
    ⟨rfl, SameCells.refl _, sameCells_append_replicate R 1⟩ h

theorem rbs_cons (u : Nat) (acc : List Nat) (bot : List Sym) :
    rbs (u :: acc) ++ bot = 1 :: 1 :: 0 :: (List.replicate u 0 ++ (rbs acc ++ bot)) := by
  simp only [rbs, List.cons_append, List.append_assoc]

/-- The right sweep: a halt, or the left sweep back to `bot` with the bounce's gaps. -/
theorem sweep (bot : List Sym) : ∀ (g : List Nat) (m : Nat) (acc : List Nat),
    (∀ y, sw m g = some y → Al bot (lfs acc ++ (tow y).tail)) → St bot m acc g
  | [], 0, acc, h => by
    show Cr (rbs acc ++ bot) (1 :: [])
    apply cr1; apply dr0 _ []; apply br0 _ []; apply cr0 _ []
    apply lsweep bot (0 :: acc)
    have e : lfs (0 :: acc) ++ [0] = (lfs acc ++ (tow [2]).tail) ++ [0] := by
      simp only [lfs, tow, List.append_assoc]; rfl
    rw [e]
    exact al_blank (h [2] rfl)
  | 0 :: g, 0, acc, _ => by
    show Cr (rbs acc ++ bot) (1 :: tow g)
    apply cr1; rw [tow_eq g]; exact dr1 _ _
  | 1 :: g, 0, acc, h => by
    show Cr (rbs acc ++ bot) (1 :: 0 :: tow g)
    apply cr1; apply dr0
    exact sweep bot g 2 acc h
  | 2 :: g, 0, acc, h => by
    show Cr (rbs acc ++ bot) (1 :: 0 :: 0 :: tow g)
    apply cr1; apply dr0; apply br0
    apply sweep bot g 0 (0 :: acc)
    intro y hy
    have e : lfs (0 :: acc) ++ (tow y).tail = lfs acc ++ (tow (2 :: y)).tail := by
      simp only [lfs, tow, List.append_assoc]
      rw [tow_eq y]; rfl
    rw [e]
    exact h (2 :: y) (by show (sw 0 g).map (2 :: ·) = _; rw [hy]; rfl)
  | (a + 3) :: g, 0, acc, h => by
    show Cr (rbs acc ++ bot) (1 :: 0 :: 0 :: 0 :: (List.replicate a 0 ++ tow g))
    apply cr1; apply dr0; apply br0; apply cr0
    apply lsweep bot (0 :: acc)
    have e : lfs (0 :: acc) ++ 0 :: (List.replicate a 0 ++ tow g) =
        lfs acc ++ (tow (2 :: (a + 1) :: g)).tail := by
      simp only [lfs, tow, List.append_assoc]; rfl
    rw [e]
    exact h _ rfl
  | [], k + 1, acc, h => by
    show Br (1 :: (List.replicate k 0 ++ (rbs acc ++ bot))) (1 :: [])
    apply br1; apply br0 _ []; apply cr0 _ []
    rw [← rbs_cons]
    apply lsweep bot (k :: acc)
    have e : lfs (k :: acc) ++ [0] = (lfs acc ++ (tow [k + 2]).tail) ++ [0] := by
      simp only [lfs, tow, List.tail_cons, List.append_assoc]
    rw [e]
    exact al_blank (h [k + 2] rfl)
  | 0 :: g, k + 1, acc, h => by
    show Br (1 :: (List.replicate k 0 ++ (rbs acc ++ bot))) (1 :: tow g)
    apply br1
    exact sweep bot g (k + 2) acc h
  | 1 :: g, k + 1, acc, h => by
    show Br (1 :: (List.replicate k 0 ++ (rbs acc ++ bot))) (1 :: 0 :: tow g)
    apply br1; apply br0
    rw [← rbs_cons]
    apply sweep bot g 0 (k :: acc)
    intro y hy
    have e : lfs (k :: acc) ++ (tow y).tail = lfs acc ++ (tow ((k + 2) :: y)).tail := by
      simp only [lfs, tow, List.append_assoc]
      rw [tow_eq y]; rfl
    rw [e]
    exact h ((k + 2) :: y) (by show (sw 0 g).map ((k + 2) :: ·) = _; rw [hy]; rfl)
  | (a + 2) :: g, k + 1, acc, h => by
    show Br (1 :: (List.replicate k 0 ++ (rbs acc ++ bot)))
      (1 :: 0 :: 0 :: (List.replicate a 0 ++ tow g))
    apply br1; apply br0; apply cr0
    rw [← rbs_cons]
    apply lsweep bot (k :: acc)
    have e : lfs (k :: acc) ++ 0 :: (List.replicate a 0 ++ tow g) =
        lfs acc ++ (tow ((k + 2) :: (a + 1) :: g)).tail := by
      simp only [lfs, tow, List.append_assoc]; rfl
    rw [e]
    exact h _ rfl

/-! ## The measure -/

/-- Zero gaps: the `11`s of the tape. -/
def cnt0 : List Nat → Nat
  | [] => 0
  | 0 :: g => cnt0 g + 1
  | (_ + 1) :: g => cnt0 g

/-- Cells up to the first zero gap. -/
def cells0 : List Nat → Nat
  | [] => 0
  | 0 :: _ => 0
  | (a + 1) :: g => a + 2 + cells0 g

/-- Past the leading gaps 2: twice the cells up to the first zero gap, and 3 more when the
    first gap is a 1. -/
def mu : List Nat → Nat
  | [] => 0
  | 0 :: _ => 0
  | 1 :: g => 7 + 2 * cells0 g
  | 2 :: g => mu g
  | (a + 3) :: g => 2 * (a + 4 + cells0 g)

theorem mu_le : ∀ g : List Nat, mu g ≤ 3 + 2 * cells0 g
  | [] => Nat.zero_le _
  | 0 :: _ => Nat.zero_le _
  | 1 :: g => by simp only [mu, cells0]; omega
  | 2 :: g => by have := mu_le g; simp only [mu, cells0]; omega
  | (a + 3) :: g => by simp only [mu, cells0]; omega

/-- No bounce adds a zero gap. -/
theorem cnt_sw : ∀ (g : List Nat) (m : Nat) (y : List Nat), sw m g = some y → cnt0 y ≤ cnt0 g
  | [], 0, y, h => by cases h; exact Nat.le_refl _
  | 0 :: _, 0, _, h => by cases h
  | 1 :: g, 0, y, h => cnt_sw g 2 y h
  | 2 :: g, 0, y, h => by
    cases e : sw 0 g with
    | none => simp only [sw, e, Option.map] at h; cases h
    | some y' =>
      simp only [sw, e, Option.map, Option.some.injEq] at h
      subst h
      exact cnt_sw g 0 y' e
  | (a + 3) :: g, 0, y, h => by
    simp only [sw, Option.some.injEq] at h
    subst h
    exact Nat.le_refl _
  | [], k + 1, y, h => by
    simp only [sw, Option.some.injEq] at h
    subst h
    exact Nat.le_refl _
  | 0 :: g, k + 1, y, h => by
    have := cnt_sw g (k + 2) y h
    show cnt0 y ≤ cnt0 g + 1
    omega
  | 1 :: g, k + 1, y, h => by
    cases e : sw 0 g with
    | none => simp only [sw, e, Option.map] at h; cases h
    | some y' =>
      simp only [sw, e, Option.map, Option.some.injEq] at h
      subst h
      exact cnt_sw g 0 y' e
  | (a + 2) :: g, k + 1, y, h => by
    simp only [sw, Option.some.injEq] at h
    subst h
    exact Nat.le_refl _

/-- A bounce that keeps every zero gap adds at most one cell before the first. -/
theorem cells_sw : ∀ g : List Nat,
    (∀ y, sw 0 g = some y → cnt0 y = cnt0 g → 1 ≤ cnt0 g → cells0 y ≤ cells0 g + 1) ∧
    (∀ y, sw 2 g = some y → cnt0 y = cnt0 g → 1 ≤ cnt0 g → cells0 y ≤ cells0 g + 3)
  | [] => ⟨fun _ _ _ h1 => absurd h1 (by decide), fun _ _ _ h1 => absurd h1 (by decide)⟩
  | 0 :: g => by
    refine ⟨fun _ h _ _ => (by cases h), fun y h hc _ => ?_⟩
    have := cnt_sw g 3 y h
    simp only [cnt0] at hc
    omega
  | 1 :: g => by
    obtain ⟨ih0, ih2⟩ := cells_sw g
    refine ⟨fun y h hc h1 => ?_, fun y h hc h1 => ?_⟩
    · have := ih2 y h hc h1
      simp only [cells0]
      omega
    · cases e : sw 0 g with
      | none => simp only [sw, e, Option.map] at h; cases h
      | some y' =>
        simp only [sw, e, Option.map, Option.some.injEq] at h
        subst h
        have := ih0 y' e hc h1
        simp only [cells0]
        omega
  | 2 :: g => by
    obtain ⟨ih0, _⟩ := cells_sw g
    refine ⟨fun y h hc h1 => ?_, fun y h _ _ => ?_⟩
    · cases e : sw 0 g with
      | none => simp only [sw, e, Option.map] at h; cases h
      | some y' =>
        simp only [sw, e, Option.map, Option.some.injEq] at h
        subst h
        have := ih0 y' e hc h1
        simp only [cells0]
        omega
    · simp only [sw, Option.some.injEq] at h
      subst h
      simp only [cells0]
      omega
  | (a + 3) :: g => by
    refine ⟨fun y h _ _ => ?_, fun y h _ _ => ?_⟩
    · simp only [sw, Option.some.injEq] at h
      subst h
      simp only [cells0]
      omega
    · simp only [sw, Option.some.injEq] at h
      subst h
      simp only [cells0]
      omega

/-- A bounce that keeps every zero gap lowers `mu`. -/
theorem mu_sw : ∀ (g y : List Nat), sw 0 g = some y → cnt0 y = cnt0 g → 1 ≤ cnt0 g →
    mu y < mu g
  | [], _, _, _, h1 => absurd h1 (by decide)
  | 0 :: _, _, h, _, _ => by cases h
  | [1], _, _, _, h1 => absurd h1 (by decide)
  | 1 :: 0 :: g, y, h, hc, _ => by
    have := cnt_sw g 3 y h
    simp only [cnt0] at hc
    omega
  | 1 :: 1 :: g, y, h, hc, h1 => by
    cases e : sw 0 g with
    | none => simp only [sw, e, Option.map] at h; cases h
    | some y' =>
      simp only [sw, e, Option.map, Option.some.injEq] at h
      subst h
      simp only [cnt0] at hc h1
      have := (cells_sw g).1 y' e hc h1
      simp only [mu, cells0]
      omega
  | 1 :: 2 :: g, y, h, _, _ => by
    simp only [sw, Option.some.injEq] at h
    subst h
    simp only [mu, cells0]
    omega
  | 1 :: (a + 3) :: g, y, h, _, _ => by
    simp only [sw, Option.some.injEq] at h
    subst h
    simp only [mu, cells0]
    omega
  | 2 :: g, y, h, hc, h1 => by
    cases e : sw 0 g with
    | none => simp only [sw, e, Option.map] at h; cases h
    | some y' =>
      simp only [sw, e, Option.map, Option.some.injEq] at h
      subst h
      simp only [cnt0] at hc h1
      have := mu_sw g y' e hc h1
      simp only [mu]
      exact this
  | 3 :: g, y, h, _, _ => by
    simp only [sw, Option.some.injEq] at h
    subst h
    simp only [mu]
    omega
  | 4 :: g, y, h, _, _ => by
    simp only [sw, Option.some.injEq] at h
    subst h
    have := mu_le g
    simp only [mu]
    omega
  | (a + 5) :: g, y, h, _, _ => by
    simp only [sw, Option.some.injEq] at h
    subst h
    simp only [mu]
    omega

/-! ## The frontier -/

/-- `B` at the left frontier: on a blank with nothing to its left. -/
def Bf (r : List Sym) : Prop := G 1 ⟨[], 0, r⟩

theorem g_right {q : Fin 4} {l : List Sym} {s : Sym} {r r' : List Sym} (h : SameCells r r')
    (h' : G q ⟨l, s, r'⟩) : G q ⟨l, s, r⟩ :=
  g_same (t := ⟨l, s, r⟩) (t' := ⟨l, s, r'⟩) ⟨rfl, SameCells.refl _, h⟩ h'

/-- One bounce from the frontier. -/
theorem bf_bounce (g : List Nat) (h : ∀ y, sw 0 g = some y → Bf (tow y)) : Bf (tow g) := by
  apply hs (step_B0 [] (tow g))
  show St [1] 0 [] g
  apply sweep [1] g 0 []
  intro y hy
  apply hs (step_A1 [] (tow y).tail)
  show Bf (1 :: (tow y).tail)
  rw [← tow_eq]
  exact h y hy

theorem dR_zero : ∀ b : Fin 2, machineClosed.dR b.val 0 = 0 := by decide

theorem classR_zeros (X : List Sym) (hX : machineClosed.classR X < 2) :
    ∀ a : Nat, machineClosed.classR (List.replicate (a + 1) 0 ++ X) = 0
  | 0 => dR_zero ⟨_, hX⟩
  | a + 1 => by
    show machineClosed.dR (machineClosed.classR (List.replicate (a + 1) 0 ++ X)) 0 = 0
    rw [classR_zeros X hX a]
    rfl

/-- A tape with no `11` is in class 1 on the right. -/
theorem classR_tow : ∀ g : List Nat, cnt0 g = 0 → machineClosed.classR (tow g) = 1
  | [], _ => rfl
  | 0 :: _, h => absurd h (Nat.succ_ne_zero _)
  | (a + 1) :: g, h => by
    have ih := classR_tow g h
    show machineClosed.dR (machineClosed.classR (List.replicate (a + 1) 0 ++ tow g)) 1 = 1
    rw [classR_zeros (tow g) (by rw [ih]; decide) a]
    rfl

theorem bf_marked (g : List Nat) (h : cnt0 g = 0) : Bf (tow g) := by
  apply g_marked
  show machineClosed.nonhalt 0 1 0 (machineClosed.classR (tow g)) = true
  rw [classR_tow g h]
  rfl

/-- Every gap sequence: induction on the zero gaps, then on `mu`. -/
theorem bf_all (n : Nat) : ∀ g : List Nat, cnt0 g = n → Bf (tow g) := by
  induction n using Nat.strongRecOn with
  | _ n ihn =>
  have key : ∀ (m : Nat) (g : List Nat), cnt0 g = n → mu g = m → Bf (tow g) := by
    intro m
    induction m using Nat.strongRecOn with
    | _ m ihm =>
    intro g hg hm
    rcases Nat.eq_zero_or_pos (cnt0 g) with h0 | hpos
    · exact bf_marked g h0
    · apply bf_bounce
      intro y hy
      have hle := cnt_sw g 0 y hy
      rcases Nat.lt_or_ge (cnt0 y) n with hlt | hge
      · exact ihn _ hlt y rfl
      · have heq : cnt0 y = cnt0 g := by omega
        have hmu := mu_sw g y hy heq hpos
        exact ihm (mu y) (by omega) y (by omega) rfl
  exact fun g hg => key _ g hg rfl

theorem tow_of : ∀ r : List Sym, ∃ g, SameCells (1 :: r) (tow g)
  | [] => ⟨[], SameCells.refl _⟩
  | x :: r => by
    obtain ⟨g, h⟩ := tow_of r
    rcases sym_cases x with rfl | rfl
    · cases g with
      | nil => exact ⟨[], (SameCells.blank_cons h.tail).cons 1⟩
      | cons a g => exact ⟨(a + 1) :: g, (h.tail.cons 0).cons 1⟩
    · exact ⟨0 :: g, h.cons 1⟩

theorem bf_one (r : List Sym) : Bf (1 :: r) := by
  obtain ⟨g, h⟩ := tow_of r
  exact g_right h (bf_all _ g rfl)

/-- `B` at the frontier, any right half. -/
theorem bf (r : List Sym) : Bf r := by
  cases r with
  | nil =>
    exact hs (step_B0 [] []) (hs (step_C0 [1] []) (hs (step_A1 [] [0]) (bf_one [0])))
  | cons x r =>
    rcases sym_cases x with rfl | rfl
    · exact hs (step_B0 [] (0 :: r)) (hs (step_C0 [1] r) (hs (step_A1 [] (0 :: r)) (bf_one (0 :: r))))
    · exact bf_one r

theorem nonhalt_AC : ∀ b : Fin 6,
    machineClosed.nonhalt 0 0 0 b.val = true ∧ machineClosed.nonhalt 0 2 0 b.val = true := by
  decide +kernel

theorem classR_lt6 (r : List Sym) : machineClosed.classR r < 6 := by
  have hwf := Mitm.wellFormed_of_check machineClosed_check
  obtain ⟨_, hR, _, hdR, _, _⟩ := machineClosed.wellFormed_spec 2 hwf
  exact machineClosed.classR_lt hR hdR r

/-- `A` at the frontier is in the closed set. -/
theorem af (r : List Sym) : G 0 ⟨[], 0, r⟩ :=
  g_marked (nonhalt_AC ⟨_, classR_lt6 r⟩).1

/-- `C` at the frontier is in the closed set. -/
theorem cf (r : List Sym) : G 2 ⟨[], 0, r⟩ :=
  g_marked (nonhalt_AC ⟨_, classR_lt6 r⟩).2

/-- The left sweep ends at the frontier on `C`, past the cells `1 1` that `D` and `B` wrote. -/
theorem al11 (X : List Sym) : Al [1, 1] X := al1 _ _ (bl1 _ _ (cf _))

/-- `D` at the frontier: one sweep, and back to the frontier on `A` or `C`, or a halt. -/
theorem df (r : List Sym) : G 3 ⟨[], 0, r⟩ := by
  apply hs (step_D0 [] r)
  show Br [1] r
  cases r with
  | nil => exact br0 [1] [] (cr0 [1, 1] [] (al11 _))
  | cons x r =>
    rcases sym_cases x with rfl | rfl
    · apply br0 [1] r
      cases r with
      | nil => exact cr0 [1, 1] [] (al11 _)
      | cons y r =>
        rcases sym_cases y with rfl | rfl
        · exact cr0 [1, 1] r (al11 _)
        · obtain ⟨g, h⟩ := tow_of r
          show G 2 ⟨[1, 1], 1, r⟩
          rw [tow_eq g] at h
          apply g_right h.tail
          have hst := sweep [1, 1] g 0 [] (fun _ _ => al11 _)
          simp only [St, Cr] at hst
          rw [tow_eq g] at hst
          exact hst
    · obtain ⟨g, h⟩ := tow_of r
      show G 1 ⟨[1], 1, r⟩
      rw [tow_eq g] at h
      apply g_right h.tail
      have hst := sweep [] g 1 [] (fun _ _ => af _)
      simp only [St, Br] at hst
      rw [tow_eq g] at hst
      exact hst

/-! ## The exempt classes, and the machine -/

/-- The left half-tapes of class 0 are the blank ones. -/
theorem blank_of_classL : ∀ L : List Sym, machineClosed.classL L = 0 →
    L = List.replicate L.length 0
  | [], _ => rfl
  | x :: L, h => by
    have hwf := Mitm.wellFormed_of_check machineClosed_check
    obtain ⟨hL, _, hdL, _, _, _⟩ := machineClosed.wellFormed_spec 2 hwf
    have hl : machineClosed.classL L < 15 := machineClosed.classL_lt hL hdL L
    have key : ∀ (a : Fin 15) (x : Fin 2), machineClosed.dL a.val x.val = 0 → a.val = 0 ∧ x = 0 := by
      decide +kernel
    obtain ⟨ha, hx⟩ := key ⟨_, hl⟩ x h
    subst hx
    exact congrArg (0 :: ·) (blank_of_classL L ha)

theorem machineExempt_spec : ∀ (a : Fin 15) (q : Fin 4) (s : Fin 2) (b : Fin 6),
    machineExempt a.val q.val s.val b.val = true → a.val = 0 ∧ s = 0 := by
  decide +kernel

/-- Every configuration in an exempt class halts or enters the closed set. -/
theorem exempt_reaches (q : Fin 4) (t : Tape 2)
    (hin : (machineClosed.mark machineExempt).inN q t = true) :
    Rank.Reaches machine (Rank.settled machineClosed) (.running q t) := by
  rw [Mitm.mark_inN] at hin
  have hwf := Mitm.wellFormed_of_check machineClosed_check
  obtain ⟨hL, hR, hdL, hdR, _, _⟩ := machineClosed.wellFormed_spec 2 hwf
  have hl : machineClosed.classL t.left < 15 := machineClosed.classL_lt hL hdL t.left
  have hr : machineClosed.classR t.right < 6 := machineClosed.classR_lt hR hdR t.right
  obtain ⟨ha, hs0⟩ := machineExempt_spec ⟨_, hl⟩ q t.head ⟨_, hr⟩ hin
  cases t with
  | mk l hd r =>
    have hs' : hd = 0 := hs0
    subst hs'
    have hl0 : l = List.replicate l.length 0 := blank_of_classL l ha
    have e : SameCells l [] := by
      rw [hl0]
      exact sameCells_append_replicate [] l.length
    show G q ⟨l, 0, r⟩
    apply g_same (t := ⟨l, 0, r⟩) (t' := ⟨[], 0, r⟩) ⟨rfl, e, SameCells.refl _⟩
    obtain ⟨v, hv⟩ := q
    match v, hv with
    | 0, _ => exact af r
    | 1, _ => exact bf r
    | 2, _ => exact cf r
    | 3, _ => exact df r
    | k + 4, h => exact absurd h (by omega)

/-- Run `machine` until it halts or enters the closed set. -/
def decider : Fin 4 → Tape 2 → Bool :=
  Rank.decideOfReaches machineClosed machine
    (Rank.reaches_of_check_exempt machineClosed_check machineRank_check exempt_reaches)

/-- `0LA1LB_1RC0LC_0LA0RD_1RB---` halts from a configuration exactly when `decider` says so. -/
theorem decided_table : MachineDecidedBy machine decider :=
  machine_decided_of_exempt exempt_reaches

/-- `machine` is the table of code 673,270,244, the hole's code in
    `decidability/data/4x2-holes.tsv`. -/
theorem code_eq : machine.code = 673270244 := by decide +kernel

/-- The same theorem for the machine of the hole's code. -/
theorem decided : MachineDecidedBy (TM.ofCode 4 2 673270244) decider := by
  rw [← code_eq, TM.ofCode_code]
  exact decided_table

end Decidability.M4N2.Bouncers.B1

#print axioms Decidability.M4N2.Bouncers.B1.decided
