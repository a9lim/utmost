import Utmost.Exempt
import Utmost.Blanks
import Utmost.Cell
import Decidability.M4N2.Blocks.T3Model

/-!
# `---0LB_1RC0LC_1RD1LD_1LA0RB`: a block bouncer, `A` on a 1 exempt

A hole of `(4, 2)` (`decidability/data/4x2-holes.tsv`, code 69,905,791), T3 of the block
bouncers (`decidability/targets/4x2-block-bouncers.md`, sections 14 to 18). `A`: 0 halts,
1 → 0LB. `B`: 0 → 1RC, 1 → 0LC. `C`: 0 → 1RD, 1 → 1LD. `D`: 0 → 1LA, 1 → 0RB.

**The reduction.** With `A:.*[1].*` exempt (`A` on a 1, whatever is around it) the rank search
finds a rank of six levels at once. The definitions from `machine` to
`machine_decided_of_exempt` are the output of

```bash
cargo run --release -- rank '---0LB_1RC0LC_1RD1LD_1LA0RB' --sweep --exempt 'A:.*[1].*' --lean machine
```

unchanged. The rest proves that every configuration with `A` on a 1 halts or enters the closed
set (`a_all`).

**Passes** (section 14). `A` on a 1 runs left with a counter mod 3 over the 1s to its left
(`lp3`, `lp1`, `lp2`, `lp2h`), writing gap blocks `1 0 0`, `1 0`, `1 1 0 0` to its right, and
turns at a 0 (`turn`): `D` on the first cell of what it wrote, `1 1` behind it. `D1` starts the
right pass, which reads the gaps between the 1s (`rw1`, `rw2`) and turns at two adjacent 1s, a
wall (`rw0`), or at a gap of 3 or more, leaving `1 0 1` (`rw3`). On the encoding below the
right pass is `T3Model.rp` (`rpm`) and the left pass is `T3Model.lp` (`lpm`, `lpX_some`).

**Encoding and junk.** At a left turn, `Zc L R Xl Xr`: left of `D` are the runs `L`, each
followed by one 0, then a second 0 and the left junk `Xl`; `D` is on the first 1 of the gap
blocks of `R`, followed by the last 1, a gap of at least 3 and the right junk `Xr`. A pass that
reaches junk turns there and the junk loses cells, so a bounce is `T3Model.next` on `(L, R)`
unless it reaches junk that is not blank, and then the left turn it reaches, read again (`pL`,
`pR`), has junk with fewer cells (`zbounce`). For fixed junk, `T3Model.settles` applies to
`Zc · · Xl Xr`: the clean bouncer with blank junk is in the closed set (`clean_base`), and with
junk that is not blank its bounce reaches the junk. Induction on the cells of the junk gives every
left turn (`zc_all`), and from there every configuration with `A` on a 1.
-/

namespace Decidability.M4N2.Blocks.T3

/-- Standard-format TM (4, 2): `---0LB_1RC0LC_1RD1LD_1LA0RB` -/
def machine : Utmost.TM 4 2 where
  trans q s := match q.val, s.val with
  | 0, 0 => .halt
  | 0, 1 => .step ⟨0, by omega⟩ .L ⟨1, by omega⟩
  | 1, 0 => .step ⟨1, by omega⟩ .R ⟨2, by omega⟩
  | 1, 1 => .step ⟨0, by omega⟩ .L ⟨2, by omega⟩
  | 2, 0 => .step ⟨1, by omega⟩ .R ⟨3, by omega⟩
  | 2, 1 => .step ⟨1, by omega⟩ .L ⟨3, by omega⟩
  | 3, 0 => .step ⟨1, by omega⟩ .L ⟨0, by omega⟩
  | 3, 1 => .step ⟨0, by omega⟩ .R ⟨1, by omega⟩
  | _, _ => .halt

def machineClosed : Utmost.Mitm :=
  Utmost.Mitm.ofTables 4 2 14 18
    [0, 1, 2, 3, 4, 5, 6, 7, 4, 4, 4, 4, 2, 3, 4, 8, 9, 10, 8, 11, 4, 12, 2, 13, 4, 4, 6, 7]
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 7, 9, 10, 7, 7, 7, 7, 11, 7, 12, 13, 2, 3, 7, 7, 14, 15, 7, 7, 16, 10, 2, 3, 12, 17, 7, 7]
    0x105021140840000000000004000000000000000000000000000210080000000000000210080000000014221000008402210080000000000004000100000000000000000000000008000000000000008000111201000000000140840000000000010000000020508840000000000000000008402448040100000000000210080000000114221000008402210080000000000000000000000000000000448040000000000000000000000000000000000000000000105021140840000210080004000000000000000000000000000140840000000000000210080004000114221000008402210080000148840000000000018000111221508840000

theorem machineClosed_check : machineClosed.check machine = true := by decide +kernel

/-- The configurations exempted from the rank: `A:.*[1].*`. -/
def machineExempt : Nat → Nat → Nat → Nat → Bool :=
  Utmost.Mitm.marksOfBits 4 2 18 0xffffc0000000000000000000000000000000ffffc0000000000000000000000000000000ffffc0000000000000000000000000000000ffffc0000000000000000000000000000000ffffc0000000000000000000000000000000ffffc0000000000000000000000000000000ffffc0000000000000000000000000000000ffffc0000000000000000000000000000000ffffc0000000000000000000000000000000ffffc0000000000000000000000000000000ffffc0000000000000000000000000000000ffffc0000000000000000000000000000000ffffc0000000000000000000000000000000ffffc0000

def machineRank : List Utmost.Level := [
  .ofPacked 4 2 14 18 1 5 0x1 0x1 0x8421084210842108421084210842108421 0x84210842108421084210842108421084210842108421 0x18c631a46330da61b46018c000000000000000000000071080701c4239ce039c4200a1505c10b821684e1284a172248721d2439ce439ce920a328ca319563a94a3280a3000000000000000000000000000000000000000000000190641a483691ad6b5a6190000000000000000000000070dc370dae1b5ad235cd70ca2509c213842688e2208a271405715c02b9ce2b9ce0148320c8319503715c373883000000000000000000000000000000000000000000000190041a480791ad1b466010000000000000000000000069ce769da73b5ad3b5b139c80500e109001684012048018c6318c6318c6318c6318ca2008a210102798a22bc02000000000000000000000000000000000000000000000190641a483711ad6b5a6190000000000000000000000069084691a4235ad235a0210a1505a10b821684e1204a1799e6799ef33def33def7988320c8319503795c37bc8300000000000000000000000000000000000000000000030cc33246600da6840c630c210842108421084210842110842108421084210842108a15060109421684e1004a168842689a2109ad108401090040900120026964242d0000000000000000000000000000000000000000000000018c601806398da9030691802108421084210842108421715c5715ce2b9ce2b9ce714a1505e10b821684e0204a1694a5695a52b5ad2b5af294a2288a211502694022bca20000000000000000000000000000000000000000000002108422484691ad6b5a6210000000000000000000000071084711a4235ad239c42108200a82100426894220802780a5781e503def2bdef280c2308c211900815e27bcc2000000000000000000000000000000000000000000000190041a480791ae1b86601021084210842108421084210842108421084210842008480500e109001684012048068842689a2109ad10842108a2008a210102698a22b402000000000000000000000000000000000000000000000190641a483711ad6b5a6190000000000000000000000068da368dad1b5ad235ad68ca2509a213442688e2208a218c6318c6318c6318c6318c8320c8319503715c373883000000000000000000000000000000000000000000000190641a483691ad6b5a6190210842108421084210842168da368dad1b5ad235ad68ca2509a213442688e2208a268da368dad1b5ad1b5ad68c8320c8319503695a36b48300000000000000000000000000000000000000000000018c631a46330da61b46018c000000000000000000000069080681a4235ad035a4200a1505a10b421684e1284a191405916402ca522ca52014a328ca319563a94a3280a3000000000000000000000000000000000000000000000190641a483711ae6b9a6190210842108421084210842110842108421084210842108a1505e10b821684e1204a168840681a2109ad008421008320c8319503695c36b483000000000000000000000000000000000000000000000190041a480791ae1b86601000000000000000000000008908489224246312462021080500e109001684012048018c6318c6318c6318c6318ca2008a210102718a22b80200000000000000000000000000000000000000000000018c601806300e2603066180210842108421084210842110842108421084210842108a15060109421784e0004a18084280a0210a1010840108a0288a011402894022aca0000000000000000000000000000000000000000000000,
  .ofPacked 4 2 14 18 2 1 0x1 0x1 0x313113313131b11131f531313331 0x111151113311115ff151ffd17f91fb755111 0x1002000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000010101003103320101000000000000000000001010110313101010100000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003100000000000000000000000010009010013501300000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000010101003001220201000000000000000000000008000053306d0000000100000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000200000000000000000300000000000000000300000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000200000005000f05004f504c0000000000000300000000000000000000000000000000000000000000000000010321010000000000000000000000000005005750000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000200000000000200000300000000000000000b00001000000000000000000000000000000000000001010200300332010100000000000000000001111311131310131510000100000200000000000000000000000000000000000000000000000000000000000000000000000000000005010500760660840500000000000000000001545c514d5fd09f5450000900000a00000004444c44c44f4f4e4440000000000f0f060000000000000000000000000000000000000000000000000100200000000000000000000005000705005fd0df0000000100200200000000000000000000000000000000000000000000000000000000000000000000000000000001010100300102010100000000000000000000000000000000000000000000000200000000000200000340000000000000000300030000000000000000000000000000000000000000000000000300000000000000000000000004000401005d7063000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000000000000000000000000000000000000000000,
  .ofPacked 4 2 14 18 1 4 0x1 0x1 0x1111111111111111111111111111 0x111111111111111111111111111111111111 0x90010000000000000000000000000000000000000000000000000070000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000050000000000000000000000010101601556050101000000000050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002080000000000000000000000c000c0c00cc00cc000000000000090000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053060000000000000000000000f000f0f000ff0000000000300000500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b00000000000000000000000000000000000000000000000000000900000008000808000880000000000000000d00000000000000000000000000000000000000000000000000000e00000000000000000000000000000000000000000000000000000700000000000000001a0011000000000000040000000000000000000000000000000000000000000000000002003060000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000090000000000000000000000000000000000000000000000000000090000000800080800088000000000000000090000000000000000000000000000000000000000000000000000000050000000000000000000000611161611556056101000030060050000000000000000000000000000000000000000000000000000000000000000000000000000000000000002053553000000000000000000000101010110111011010000030050050000000522252522756257522000000000040102500000000000000000000000000000000000000000000000090010000000000000000000000900090900aaa09a000000030010070000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050000000000000000000000000000000000000000000000000000050000000a000a0a0009a000000000000000070001700000000000000000000000000000000000000000000000000000000000000000000000000000000000000003000000000000090000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000,
  .ofPacked 4 2 14 18 2 1 0x1 0x1 0x91f3133199999931f31391311399 0x51999999519951939919f399d97199559999 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000005700500000000000000a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000200000000000000000000000000000000000300000000000000000000000000000000000000000000000000000000100000000000000000000000000000004700500000000000000a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000303100000000000000000000000000000000000000000000000200200000001000101000600401000000000000000001000000000000000000000000000000000000000000000000100000000000000000000000005000505000000300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000200000000000000000d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  .ofPacked 4 2 14 18 1 2 0x1 0x1 0x55555555555555 0x555555555555555555 0x800000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000c00000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000c00000000000000000400000000000000000000000000010000000000000000000000000800000000000000000000000000000000000000000000010000000000000000000000010800040440c11000000000000000000000000000000000800000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  .ofPacked 4 2 14 18 3 1 0x1 0x1 0x83c1e0f0783c1e0f0783c1e0f0783c1e0f0783c1e0f0783c1e0f0783c1e0f31 0xa4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269349a4d269391 0x28140a05028140a05028140a05028140a05028148241209048241209048241209048241209048241209048241209048241209048241209048241209040a05028140a05028140a05028140a05028140a06209048241209048241209048241209048241209040a05028140a05028140a05028140a05028140a06209048241209048241209048241209048241209040000000000000000000000000000000000000000028140a05028140a05028140a05028140a05028148241209048241209048241209048241209048241209048241209048241209048241209048241209040a05028140a05028140a05028140a05028140a06209048241209048241209048241209048241209040a05028140a05028140a05028140a05028140a06209048241209048241209048241209048241209040000000000000000000000000000000000000000028140a05028140a05028140a05028140a05028148241209048241209048241209048241209048241209048241209048241209048241209048241209040a05028140a05028140a05028140a05028140a06209048241209048241209048241209048241209040a05028140a05028140a05028140a05028140a06209048241209048241209048241209048241209040000000000000000000000000000000000000000028140a05028140a05028140a05028140a05028148241209048241209048241209048241209048241209048241209048241209048241209048241209040a05028140a05028140a05028140a05028140a06209048241209048241209048241209048241209040a05028140a05028140a05028140a05028140a06209048241209048241209048241209048241209040000000000000000000000000000000000000000028140a05028140a05028140a05028140a05028148241209048241209048241209048241209048241209048241209048241209048241209048241209040a05028140a05028140a05028140a05028140a06209048241209048241209048241209048241209040a05028140a05028140a05028140a05028140a06209048241209048241209048241209048241209040000000000000000000000000000000000000000028140a05028140a05028140a05028140a05028148241209048241209048241209048241209048241209048241209048241209048241209048241209040a05028140a05028140a05028140a05028140a06209048241209048241209048241209048241209040a05028140a05028140a05028140a05028140a06209048241209048241209048241209048241209040000000000000000000000000000000000000000028140a05028140a05028140a05028140a05028148241209048241209048241209048241209048241209048241209048241209048241209048241209040a05028140a05028140a05028140a05028140a06209048241209048241209048241209048241209040a05028140a05028140a05028140a05028140a06209048241209048241209048241209048241209040000000000000000000000000000000000000000028140a05028140a05028140a05028140a05028148241209048241209048241209048241209048241209048241209048241209048241209048241209040a05028140a05028140a05028140a05028140a06209048241209048241209048241209048241209040a05028140a05028140a05028140a05028140a06209048241209048241209048241209048241209040000000000000000000000000000000000000000028140a05028140a05028140a05028140a05028148241209048241209048241209048241209048241209048241209048241209048241209048241209040a05028140a05028140a05028140a05028140a06209048241209048241209048241209048241209040a05028140a05028140a05028140a05028140a06209048241209048241209048241209048241209040000000000000000000000000000000000000000028140a05028140a05028140a05028140a05028148241209048241209048241209048241209048241209048241209048241209048241209048241209040a05028140a05028140a05028140a05028140a06209048241209048241209048241209048241209040a05028140a05028140a05028140a05028140a06209048241209048241209048241209048241209040000000000000000000000000000000000000000028140a05028140a05028140a05028140a05028148241209048241209048241209048241209048241209048241209048241209048241209048241209040a05028140a05028140a05028140a05028140a06209048241209048241209048241209048241209040a05028140a05028140a05028140a05028140a06209048241209048241209048241209048241209040000000000000000000000000000000000000000028140a05028140a05028140a05028140a05028148241209048241209048241209048241209048241209048241209048241209048241209048241209040a05028140a05028140a05028140a05028140a06209048241209048241209048241209048241209040a05028140a05028140a05028140a05028140a06209048241209048241209048241209048241209040000000000000000000000000000000000000000028140a05028140a05028140a05028140a05028148241209048241209048241209048241209048241209048241209048241209048241209048241209040a05028140a05028140a05028140a05028140a06209048241209048241209048241209048241209040a05028140a05028140a05028140a05028140a06209048241209048241209048241209048241209040000000000000000000000000000000000000000028140a05028140a05028140a05028140a05028149048241209048241209048241209048241209048209048241209048241209048241209048241209040a05028140a05028140a05028140a05028140a06209048241209048241209048241209048241209040a05028140a05028140a05028140a05028140a06209048241209048241209048241209048241209040000000000000000000000000000000000000000]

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
open Decidability.M4N2.Blocks.T3Model (Gp bump rp lp acc0 next cleanR Pos pos_rp pos_lp settles)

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

theorem g_A0 (l r : List Sym) : G 0 ⟨l, 0, r⟩ := ⟨1, rfl⟩

theorem step_A1 (l r : List Sym) :
    step machine (.running 0 ⟨l, 1, r⟩) = .running 1 ⟨l.tail, hd0 l, 0 :: r⟩ := by
  cases l <;> rfl

theorem step_B0 (l r : List Sym) :
    step machine (.running 1 ⟨l, 0, r⟩) = .running 2 ⟨1 :: l, hd0 r, r.tail⟩ := by
  cases r <;> rfl

theorem step_B1 (l r : List Sym) :
    step machine (.running 1 ⟨l, 1, r⟩) = .running 2 ⟨l.tail, hd0 l, 0 :: r⟩ := by
  cases l <;> rfl

theorem step_C0 (l r : List Sym) :
    step machine (.running 2 ⟨l, 0, r⟩) = .running 3 ⟨1 :: l, hd0 r, r.tail⟩ := by
  cases r <;> rfl

theorem step_C1 (l r : List Sym) :
    step machine (.running 2 ⟨l, 1, r⟩) = .running 3 ⟨l.tail, hd0 l, 1 :: r⟩ := by
  cases l <;> rfl

theorem step_D0 (l r : List Sym) :
    step machine (.running 3 ⟨l, 0, r⟩) = .running 0 ⟨l.tail, hd0 l, 1 :: r⟩ := by
  cases l <;> rfl

theorem step_D1 (l r : List Sym) :
    step machine (.running 3 ⟨l, 1, r⟩) = .running 1 ⟨0 :: l, hd0 r, r.tail⟩ := by
  cases r <;> rfl

/-! ## Views

`Al l r`: `A` on the first cell of `l` (nearest first), `r` to its right, and so for `Bl`, `Cl`,
`Dl`. `Ar l w`: `A` on the first cell of `w`, `l` to its left, and so for `Br`, `Cr`, `Dr`. An
empty list reads as blank. `Al (x :: l) r` and `Ar l (x :: r)` are the same configuration. -/

def Al (l r : List Sym) : Prop := G 0 ⟨l.tail, hd0 l, r⟩
def Bl (l r : List Sym) : Prop := G 1 ⟨l.tail, hd0 l, r⟩
def Cl (l r : List Sym) : Prop := G 2 ⟨l.tail, hd0 l, r⟩
def Dl (l r : List Sym) : Prop := G 3 ⟨l.tail, hd0 l, r⟩
def Ar (l w : List Sym) : Prop := G 0 ⟨l, hd0 w, w.tail⟩
def Br (l w : List Sym) : Prop := G 1 ⟨l, hd0 w, w.tail⟩
def Cr (l w : List Sym) : Prop := G 2 ⟨l, hd0 w, w.tail⟩
def Dr (l w : List Sym) : Prop := G 3 ⟨l, hd0 w, w.tail⟩

theorem ar0 (l w : List Sym) : Ar l (0 :: w) := g_A0 l w
theorem al0 (l r : List Sym) : Al (0 :: l) r := g_A0 l r
theorem ar1 (l w : List Sym) (h : Bl l (0 :: w)) : Ar l (1 :: w) := hs (step_A1 l w) h
theorem bl0 (l r : List Sym) (h : Cr (1 :: l) r) : Bl (0 :: l) r := hs (step_B0 l r) h
theorem br0 (l w : List Sym) (h : Cr (1 :: l) w) : Br l (0 :: w) := hs (step_B0 l w) h
theorem bl1 (l r : List Sym) (h : Cl l (0 :: r)) : Bl (1 :: l) r := hs (step_B1 l r) h
theorem br1 (l w : List Sym) (h : Cl l (0 :: w)) : Br l (1 :: w) := hs (step_B1 l w) h
theorem cl0 (l r : List Sym) (h : Dr (1 :: l) r) : Cl (0 :: l) r := hs (step_C0 l r) h
theorem cr0 (l w : List Sym) (h : Dr (1 :: l) w) : Cr l (0 :: w) := hs (step_C0 l w) h
theorem cl1 (l r : List Sym) (h : Dl l (1 :: r)) : Cl (1 :: l) r := hs (step_C1 l r) h
theorem cr1 (l w : List Sym) (h : Dl l (1 :: w)) : Cr l (1 :: w) := hs (step_C1 l w) h
theorem dl0 (l r : List Sym) (h : Al l (1 :: r)) : Dl (0 :: l) r := hs (step_D0 l r) h
theorem dr0 (l w : List Sym) (h : Al l (1 :: w)) : Dr l (0 :: w) := hs (step_D0 l w) h
theorem dl1 (l r : List Sym) (h : Br (0 :: l) r) : Dl (1 :: l) r := hs (step_D1 l r) h
theorem dr1 (l w : List Sym) (h : Br (0 :: l) w) : Dr l (1 :: w) := hs (step_D1 l w) h

/-- `Dr` reads the blank as a 0. -/
theorem dr_nil (l : List Sym) (h : Dr l [0]) : Dr l [] := h

/-! ## The passes (section 14)

`Ar l (1 :: r)` is `A` on a 1, the left pass; `Dr (1 :: 1 :: l) w` is the left turn, `D` on the
first cell of `w` with `1 1` behind it; `Br (0 :: l) w` is the right pass, `B` on the first cell
of `w` with a 0 behind it. -/

/-- The left turn: `A` on a 1 with a 0 to its left. -/
theorem turn (l r : List Sym) (h : Dr (1 :: 1 :: l) r) : Ar (0 :: l) (1 :: r) :=
  ar1 _ _ (bl0 _ _ (cr0 _ _ h))

/-- The left pass, remainder 1: `1 0` is emitted and `A` moves onto the 0. -/
theorem lp1 (l r : List Sym) (h : Ar l (1 :: 1 :: 0 :: r)) : Ar (1 :: 0 :: l) (1 :: r) :=
  ar1 _ _ (bl1 _ _ (cl0 _ _ (dr0 _ _ h)))

/-- The left pass, three 1s: `1 0 0` is emitted. -/
theorem lp3 (l r : List Sym) (h : Ar l (1 :: 1 :: 0 :: 0 :: r)) : Ar (1 :: 1 :: 1 :: l) (1 :: r) :=
  ar1 _ _ (bl1 _ _ (cl1 _ _ (dl1 _ _ (br1 _ _ (cl0 _ _ (dr0 _ _ h))))))

/-- The left pass, remainder 2: `1 1 0 0` is emitted and `A` takes a 1 of the next run. -/
theorem lp2 (l r : List Sym) (h : Ar l (1 :: 1 :: 1 :: 0 :: 0 :: r)) :
    Ar (1 :: 1 :: 0 :: 1 :: l) (1 :: r) :=
  ar1 _ _ (bl1 _ _ (cl1 _ _ (dl0 _ _ h)))

/-- Remainder 2 with no next run halts. -/
theorem lp2h (l r : List Sym) : Ar (1 :: 1 :: 0 :: 0 :: l) (1 :: r) :=
  ar1 _ _ (bl1 _ _ (cl1 _ _ (dl0 _ _ (al0 _ _))))

/-- The right pass at a wall (a gap 0): the left pass starts. -/
theorem rw0 (l w : List Sym) (h : Ar l (1 :: 1 :: w)) : Br (0 :: l) (1 :: w) :=
  br1 _ _ (cl0 _ _ (dr0 _ _ h))

/-- The right pass over a gap 1: the run behind gains two 1s. -/
theorem rw1 (l w : List Sym) (h : Br (0 :: 1 :: 1 :: l) w) : Br (0 :: l) (0 :: 1 :: w) :=
  br0 _ _ (cr1 _ _ (dl1 _ _ (br1 _ _ (cl0 _ _ (dr0 _ _ (turn _ _ (dr1 _ _ h)))))))

/-- The right pass over a gap 2: a run of two 1s is pushed. -/
theorem rw2 (l w : List Sym) (h : Br (0 :: 1 :: 1 :: 0 :: l) w) : Br (0 :: l) (0 :: 0 :: 1 :: w) :=
  br0 _ _ (cr0 _ _ (dr1 _ _ h))

/-- The right pass at a gap of 3 or more: it turns, leaving `1 0 1` for `0 0 0`. -/
theorem rw3 (l w : List Sym) (h : Ar l (1 :: 1 :: 0 :: 1 :: w)) : Br (0 :: l) (0 :: 0 :: 0 :: w) :=
  br0 _ _ (cr0 _ _ (dr0 _ _ (ar1 _ _ (bl1 _ _ (cl0 _ _ (dr0 _ _ h))))))

/-! ## The encoding

At a left turn, the cells left of `D` are `cL L (0 :: Xl)`: the runs `L` nearest first, each
followed by one 0, and past the last a second 0 and the left junk `Xl`. `D` is on the first cell
of `wpre R (1 :: 0 :: 0 :: 0 :: Xr)`: the gaps `R` as blocks (`1` a wall, `1 0` a gap 1,
`1 0 0` a gap 2), the last 1, then a gap of at least 3 and the right junk `Xr`. -/

/-- Runs of 1s, nearest first, each followed by one 0, in front of `X`. -/
def cL : List Nat → List Sym → List Sym
  | [], X => X
  | r :: L, X => List.replicate r 1 ++ 0 :: cL L X

/-- The blocks of the gaps `R` in front of `r`. -/
def wpre : List Gp → List Sym → List Sym
  | [], r => r
  | .w :: R, r => 1 :: wpre R r
  | .o :: R, r => 1 :: 0 :: wpre R r
  | .t :: R, r => 1 :: 0 :: 0 :: wpre R r

theorem wpre_append : ∀ (A B : List Gp) (r : List Sym), wpre (A ++ B) r = wpre A (wpre B r)
  | [], _, _ => rfl
  | .w :: A, B, r => by simp only [List.cons_append, wpre, wpre_append A B r]
  | .o :: A, B, r => by simp only [List.cons_append, wpre, wpre_append A B r]
  | .t :: A, B, r => by simp only [List.cons_append, wpre, wpre_append A B r]

/-- The blocks start with a 1 when what follows does. -/
theorem wpre_one : ∀ (R : List Gp) (x : List Sym), ∃ y, wpre R (1 :: x) = 1 :: y
  | [], x => ⟨x, rfl⟩
  | .w :: _, _ => ⟨_, rfl⟩
  | .o :: _, _ => ⟨_, rfl⟩
  | .t :: _, _ => ⟨_, rfl⟩

theorem cL_bump : ∀ (L : List Nat) (Y : List Sym), L ≠ [] → cL (bump L) Y = 1 :: 1 :: cL L Y
  | [], _, h => absurd rfl h
  | _ :: _, _, _ => rfl

theorem bump_ne (L : List Nat) : bump L ≠ [] := by
  cases L <;> simp [bump]

/-- A left turn with runs `L`, gaps `R` and junk `Xl`, `Xr`. -/
def Zc (L : List Nat) (R : List Gp) (Xl Xr : List Sym) : Prop :=
  Dr (cL L (0 :: Xl)) (wpre R (1 :: 0 :: 0 :: 0 :: Xr))

/-! ## The right pass -/

/-- What the right pass hands to the left pass: `A` on a 1 with the runs `L1` to its left, and to
its right the gaps past the wall (the wall gone) or, at the right frontier, a gap 1 and the junk
past the first `0 0 0`. -/
def rk (Xl Xr : List Sym) : List Nat × List Gp → Prop
  | (L1, []) => Ar (cL L1 (0 :: Xl)) (1 :: wpre [.o] (1 :: Xr))
  | (L1, .w :: S) => Ar (cL L1 (0 :: Xl)) (1 :: wpre S (1 :: 0 :: 0 :: 0 :: Xr))
  | _ => True

/-- The right pass reads the gaps up to the first wall, as `rp` does. -/
theorem rpm (Xl Xr : List Sym) : ∀ (R : List Gp) (L : List Nat), L ≠ [] → rk Xl Xr (rp L R) →
    Br (0 :: cL L (0 :: Xl)) (wpre R (1 :: 0 :: 0 :: 0 :: Xr)).tail
  | [], _, _, h => rw3 _ _ h
  | .w :: R, _, _, h => by
    obtain ⟨y, hy⟩ := wpre_one R (0 :: 0 :: 0 :: Xr)
    show Br _ (wpre R _)
    rw [hy]
    apply rw0
    rw [← hy]
    exact h
  | .o :: R, L, hne, h => by
    obtain ⟨y, hy⟩ := wpre_one R (0 :: 0 :: 0 :: Xr)
    show Br _ (0 :: wpre R _)
    rw [hy]
    apply rw1
    have := rpm Xl Xr R (bump L) (bump_ne L) h
    rw [cL_bump L _ hne, hy] at this
    exact this
  | .t :: R, L, _, h => by
    obtain ⟨y, hy⟩ := wpre_one R (0 :: 0 :: 0 :: Xr)
    show Br _ (0 :: 0 :: wpre R _)
    rw [hy]
    apply rw2
    have := rpm Xl Xr R (2 :: L) (List.cons_ne_nil _ _) h
    rw [hy] at this
    exact this

/-! ## The left pass -/

/-- Each three 1s of a run emit a gap 2. -/
theorem runq (Y : List Sym) : ∀ (q : Nat) (r : List Sym),
    Ar Y (1 :: wpre (List.replicate q .t) r) → Ar (List.replicate (3 * q) 1 ++ Y) (1 :: r)
  | 0, _, h => h
  | q + 1, r, h => by
    rw [show 3 * (q + 1) = 3 + 3 * q by omega, ← List.replicate_append_replicate, List.append_assoc]
    apply lp3
    apply runq Y q (1 :: 0 :: 0 :: r)
    have e : wpre (List.replicate q Gp.t) (1 :: 0 :: 0 :: r) = wpre (List.replicate (q + 1) .t) r := by
      rw [List.replicate_succ', wpre_append]; rfl
    rw [e]
    exact h

/-- The left pass on the machine: `lp`, with the left list at the turn in place of the runs. -/
def lpX : Nat → List Nat → List Sym → List Gp → Option (List Sym × List Gp)
  | 0, [], X, acc => some (X, acc)
  | _ + 1, [], _, _ => none
  | c, r :: L, X, acc =>
    if (r - c) % 3 = 0 then some (cL L (0 :: X), List.replicate ((r - c) / 3) .t ++ acc)
    else if (r - c) % 3 = 1 then lpX 0 L X (.o :: (List.replicate ((r - c) / 3) .t ++ acc))
    else lpX 1 L X (.w :: (List.replicate ((r - c) / 3 + 1) .t ++ acc))

/-- Whether the left pass reaches the left junk: it turns at the last run or runs past it. -/
def lpT : Nat → List Nat → Bool
  | 0, [] => true
  | _ + 1, [] => false
  | c, r :: L =>
    if (r - c) % 3 = 0 then L.isEmpty
    else if (r - c) % 3 = 1 then lpT 0 L
    else lpT 1 L

/-- The first run with the carry taken off. -/
def subc (c : Nat) : List Nat → List Nat
  | [] => []
  | r :: L => (r - c) :: L

theorem subc_zero (L : List Nat) : subc 0 L = L := by
  cases L <;> rfl

/-- Where the left pass ends: the left turn, or nothing if the machine halts. -/
def lk (r : List Sym) : Option (List Sym × List Gp) → Prop
  | none => True
  | some (l', R') => Dr (1 :: 1 :: l') (wpre R' r)

/-- The left pass, from `A` on a 1 with the runs `L` to its left (the first less the carry `c`)
and the gaps `acc` to its right. -/
theorem lpm (X r_ : List Sym) : ∀ (c : Nat) (L : List Nat) (acc : List Gp), Pos L → c ≤ 1 →
    (c = 1 → L ≠ []) → lk r_ (lpX c L X acc) → Ar (cL (subc c L) (0 :: X)) (1 :: wpre acc r_)
  | 0, [], _, _, _, _, h => turn _ _ h
  | _ + 1, [], _, _, _, hc, _ => absurd rfl (hc (by omega))
  | c, r :: L, acc, hp, hc1, _, h => by
    have hL : Pos L := fun x hx => hp x (List.mem_cons_of_mem r hx)
    obtain ⟨q, s, hs3, hv⟩ : ∃ q s, s < 3 ∧ r - c = 3 * q + s :=
      ⟨(r - c) / 3, (r - c) % 3, Nat.mod_lt _ (by omega), (Nat.div_add_mod _ _).symm⟩
    have e1 : (r - c) % 3 = s := by omega
    have e2 : (r - c) / 3 = q := by omega
    show Ar (List.replicate (r - c) 1 ++ 0 :: cL L (0 :: X)) (1 :: wpre acc r_)
    rw [hv, ← List.replicate_append_replicate, List.append_assoc]
    apply runq
    rw [← wpre_append]
    rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2) with rfl | rfl | rfl
    · simp only [lpX, e1, e2, if_true] at h
      exact turn _ _ h
    · simp only [lpX, e1, e2, Nat.reduceEqDiff, ite_true, ite_false] at h
      apply lp1
      have := lpm X r_ 0 L (.o :: (List.replicate q .t ++ acc)) hL (by omega)
        (fun h => absurd h (by decide)) h
      rw [subc_zero] at this
      exact this
    · simp only [lpX, e1, e2, Nat.reduceEqDiff, ite_false] at h
      have ih := fun hne => lpm X r_ 1 L (.w :: (List.replicate (q + 1) .t ++ acc)) hL
        (Nat.le_refl _) (fun _ => hne) h
      cases L with
      | nil => exact lp2h _ _
      | cons r' L' =>
        have := ih (List.cons_ne_nil _ _)
        obtain ⟨r'', rfl⟩ : ∃ r'', r' = r'' + 1 :=
          ⟨r' - 1, by have := hp r' (by simp); omega⟩
        show Ar (1 :: 1 :: 0 :: 1 :: (List.replicate r'' 1 ++ 0 :: cL L' (0 :: X))) _
        apply lp2
        exact this

/-- The machine's left pass is `lp`; where it reaches the left junk, the runs are `[2]` and the
left list is the junk with one 0 or none in front. -/
theorem lpX_some (X : List Sym) : ∀ (c : Nat) (L : List Nat) (acc : List Gp) (l' : List Sym)
    (R' : List Gp), lpX c L X acc = some (l', R') → ∃ L', lp c L acc = some (L', R') ∧
      ((lpT c L = false ∧ 1 :: 1 :: l' = cL L' (0 :: X)) ∨
       (lpT c L = true ∧ L' = [2] ∧ (l' = X ∨ l' = 0 :: X)))
  | 0, [], acc, l', R', h => by
    simp only [lpX, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨[2], rfl, Or.inr ⟨rfl, rfl, Or.inl rfl⟩⟩
  | _ + 1, [], _, _, _, h => by simp [lpX] at h
  | c, r :: L, acc, l', R', h => by
    by_cases h0 : (r - c) % 3 = 0
    · simp only [lpX, h0, if_true, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨bump L, by simp [lp, h0], ?_⟩
      cases L with
      | nil => exact Or.inr ⟨by simp [lpT, h0], rfl, Or.inr rfl⟩
      | cons s L => exact Or.inl ⟨by simp [lpT, h0], (cL_bump _ _ (List.cons_ne_nil _ _)).symm⟩
    · by_cases h1 : (r - c) % 3 = 1
      · simp only [lpX, h1, if_true] at h
        obtain ⟨L', h2, h3⟩ := lpX_some X 0 L _ l' R' h
        exact ⟨L', by simp [lp, h1, h2], by simpa [lpT, h0, h1] using h3⟩
      · simp only [lpX, h0, h1, if_false] at h
        obtain ⟨L', h2, h3⟩ := lpX_some X 1 L _ l' R' h
        exact ⟨L', by simp [lp, h0, h1, h2], by simpa [lpT, h0, h1] using h3⟩

theorem lp_ne : ∀ (c : Nat) (L : List Nat) (acc : List Gp) (L' : List Nat) (R' : List Gp),
    lp c L acc = some (L', R') → L' ≠ []
  | 0, [], _, _, _, h => by
    simp only [lp, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]; simp
  | _ + 1, [], _, _, _, h => by simp [lp] at h
  | c, r :: L, acc, L', R', h => by
    simp only [lp] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1]; exact bump_ne L
    · split at h
      · exact lp_ne 0 L _ L' R' h
      · exact lp_ne 1 L _ L' R' h

theorem rp_ne : ∀ (L : List Nat) (R : List Gp), L ≠ [] → (rp L R).1 ≠ []
  | _, [], h => h
  | _, .w :: _, h => h
  | L, .o :: R, _ => rp_ne (bump L) R (bump_ne L)
  | L, .t :: R, _ => rp_ne (2 :: L) R (List.cons_ne_nil _ _)

/-! ## The junk

`cells X`: the cells of `X` up to its last 1, so a blank list has none. -/

def cells : List Sym → Nat
  | [] => 0
  | x :: l => if cells l = 0 then x.val else cells l + 1

theorem cells_1 (l : List Sym) : cells (1 :: l) = cells l + 1 := by
  show (if cells l = 0 then (1 : Sym).val else cells l + 1) = cells l + 1
  split <;> simp_all

theorem cells_0 (l : List Sym) : cells (0 :: l) = if cells l = 0 then 0 else cells l + 1 := rfl

theorem cells_same : ∀ {R : List Sym}, cells R = 0 → SameCells R []
  | [], _ => SameCells.refl _
  | 1 :: l, h => absurd h (by rw [cells_1]; omega)
  | 0 :: l, h => SameCells.blank_cons (cells_same (by
      rw [cells_0] at h
      by_cases hl : cells l = 0
      · exact hl
      · rw [if_neg hl] at h; exact absurd h (by omega)))

/-- A 0 in front adds one cell, or none to a blank list. -/
theorem cells_0_ge (l : List Sym) : cells l ≤ cells (0 :: l) := by
  rw [cells_0]
  split
  · rename_i h; rw [h]; exact Nat.le_refl _
  · exact Nat.le_succ _

theorem cells_0_lt {l : List Sym} (h : cells (0 :: l) ≠ 0) : cells l < cells (0 :: l) := by
  rw [cells_0] at h ⊢
  split
  · rename_i h'; rw [if_pos h'] at h; exact absurd rfl h
  · exact Nat.lt_succ_self _

theorem cells_0_zero {l : List Sym} (h : cells l = 0) : cells (0 :: l) = 0 := by
  rw [cells_0, if_pos h]

theorem cells_0_pos {l : List Sym} (h : cells l ≠ 0) : cells (0 :: l) = cells l + 1 := by
  rw [cells_0, if_neg h]

theorem same_blank {a b : List Sym} (ha : cells a = 0) (hb : cells b = 0) : SameCells a b :=
  (cells_same ha).trans (cells_same hb).symm

theorem same_app : ∀ (p : List Sym) {a b : List Sym}, SameCells a b → SameCells (p ++ a) (p ++ b)
  | [], _, _, h => h
  | x :: p, _, _, h => (same_app p h).cons x

theorem same_wpre : ∀ (R : List Gp) {a b : List Sym}, SameCells a b → SameCells (wpre R a) (wpre R b)
  | [], _, _, h => h
  | .w :: R, _, _, h => (same_wpre R h).cons 1
  | .o :: R, _, _, h => ((same_wpre R h).cons 0).cons 1
  | .t :: R, _, _, h => (((same_wpre R h).cons 0).cons 0).cons 1

theorem dr_same {l l2 w w2 : List Sym} (h1 : SameCells l l2) (h2 : SameCells w w2) (h : Dr l2 w2) :
    Dr l w :=
  g_same (t' := ⟨l2, hd0 w2, w2.tail⟩) ⟨h2.headD, h1, h2.tail⟩ h

theorem ar_same {l l2 w : List Sym} (h1 : SameCells l l2) (h : Ar l2 w) : Ar l w :=
  g_same (t' := ⟨l2, hd0 w, w.tail⟩) ⟨rfl, h1, SameCells.refl _⟩ h

/-- Any left list, read as runs: `1^k X` is runs, a `0 0`, and junk with fewer cells than `X`
unless `X` is blank. -/
theorem pL : ∀ (X : List Sym) (k : Nat), 1 ≤ k → ∃ L X2, Pos L ∧ L ≠ [] ∧
    SameCells (List.replicate k 1 ++ X) (cL L (0 :: X2)) ∧ cells X2 ≤ cells X ∧
      (cells X ≠ 0 → cells X2 < cells X)
  | [], k, hk => ⟨[k], [], by intro r hr; simp at hr; omega, List.cons_ne_nil _ _,
      same_app _ (same_blank rfl rfl), Nat.le_refl _, fun h => absurd rfl h⟩
  | 1 :: X, k, _ => by
    obtain ⟨L, X2, h1, h2, h3, h4, _⟩ := pL X (k + 1) (by omega)
    refine ⟨L, X2, h1, h2, ?_, by rw [cells_1]; omega, fun _ => by rw [cells_1]; omega⟩
    rw [List.replicate_succ', List.append_assoc] at h3
    exact h3
  | [0], k, hk => ⟨[k], [], by intro r hr; simp at hr; omega, List.cons_ne_nil _ _,
      same_app _ (same_blank rfl rfl), Nat.le_refl _, fun h => absurd rfl h⟩
  | 0 :: 0 :: X, k, hk => ⟨[k], X, by intro r hr; simp at hr; omega, List.cons_ne_nil _ _,
      SameCells.refl _, Nat.le_trans (cells_0_ge X) (cells_0_ge (0 :: X)),
      fun h => Nat.lt_of_le_of_lt (cells_0_ge X) (cells_0_lt h)⟩
  | 0 :: 1 :: X, k, hk => by
    obtain ⟨L, X2, h1, h2, h3, h4, _⟩ := pL X 1 (Nat.le_refl _)
    refine ⟨k :: L, X2, ?_, List.cons_ne_nil _ _, same_app _ (h3.cons 0), ?_, fun _ => ?_⟩
    · intro r hr
      rcases List.mem_cons.1 hr with rfl | hr
      · exact hk
      · exact h1 r hr
    · rw [cells_0_pos (by rw [cells_1]; omega), cells_1]; omega
    · rw [cells_0_pos (by rw [cells_1]; omega), cells_1]; omega

/-- Any left list, read as runs (possibly none). -/
theorem pL0 : ∀ X : List Sym, ∃ L X2, Pos L ∧ SameCells X (cL L (0 :: X2))
  | [] => ⟨[], [], fun _ h => absurd h (List.not_mem_nil), same_blank rfl rfl⟩
  | 0 :: X => ⟨[], X, fun _ h => absurd h (List.not_mem_nil), SameCells.refl _⟩
  | 1 :: X => by
    obtain ⟨L, X2, h1, _, h3, _⟩ := pL X 1 (Nat.le_refl _)
    exact ⟨L, X2, h1, h3⟩

/-- Any right word, read as gaps: `1 X` is gap blocks, a gap of 3 or more, and junk with fewer
cells than `X` unless `X` is blank. -/
theorem pR : ∀ X : List Sym, ∃ R X2, SameCells (1 :: X) (wpre R (1 :: 0 :: 0 :: 0 :: X2)) ∧
    cells X2 ≤ cells X ∧ (cells X ≠ 0 → cells X2 < cells X)
  | [] => ⟨[], [], (same_blank rfl rfl).cons 1, Nat.le_refl _, fun h => absurd rfl h⟩
  | 1 :: X => by
    obtain ⟨R, X2, h1, h2, _⟩ := pR X
    exact ⟨.w :: R, X2, h1.cons 1, by rw [cells_1]; omega, fun _ => by rw [cells_1]; omega⟩
  | [0] => ⟨[], [], (same_blank rfl rfl).cons 1, Nat.le_refl _, fun h => absurd rfl h⟩
  | 0 :: 1 :: X => by
    obtain ⟨R, X2, h1, h2, _⟩ := pR X
    refine ⟨.o :: R, X2, (h1.cons 0).cons 1, ?_, fun _ => ?_⟩
    · rw [cells_0_pos (by rw [cells_1]; omega), cells_1]; omega
    · rw [cells_0_pos (by rw [cells_1]; omega), cells_1]; omega
  | [0, 0] => ⟨[], [], (same_blank rfl rfl).cons 1, Nat.le_refl _, fun h => absurd rfl h⟩
  | 0 :: 0 :: 1 :: X => by
    obtain ⟨R, X2, h1, h2, _⟩ := pR X
    refine ⟨.t :: R, X2, ((h1.cons 0).cons 0).cons 1, ?_, fun _ => ?_⟩
    · rw [cells_0_pos (by rw [cells_0_pos (by rw [cells_1]; omega), cells_1]; omega),
        cells_0_pos (by rw [cells_1]; omega), cells_1]; omega
    · rw [cells_0_pos (by rw [cells_0_pos (by rw [cells_1]; omega), cells_1]; omega),
        cells_0_pos (by rw [cells_1]; omega), cells_1]; omega
  | 0 :: 0 :: 0 :: X => ⟨[], X, SameCells.refl _,
      Nat.le_trans (Nat.le_trans (cells_0_ge X) (cells_0_ge (0 :: X))) (cells_0_ge (0 :: 0 :: X)),
      fun h => Nat.lt_of_le_of_lt (Nat.le_trans (cells_0_ge X) (cells_0_ge (0 :: X)))
        (cells_0_lt h)⟩

/-! ## One bounce with junk

A bounce from `Zc L R Xl Xr` is `next` on `(L, R)` unless a pass reaches junk that is not blank;
then the left list or the right word is read again, and the junk has fewer cells. -/

/-- Where the left pass reached the left junk, the left list is read again. -/
theorem leftRes (Xl : List Sym) (L' : List Nat) (l' : List Sym) (b : Bool) (hp : Pos L')
    (hne : L' ≠ [])
    (h : (b = false ∧ 1 :: 1 :: l' = cL L' (0 :: Xl)) ∨
      (b = true ∧ L' = [2] ∧ (l' = Xl ∨ l' = 0 :: Xl))) :
    ∃ L2 X2, Pos L2 ∧ L2 ≠ [] ∧ SameCells (1 :: 1 :: l') (cL L2 (0 :: X2)) ∧
      ((L2 = L' ∧ X2 = Xl ∧ (b = true → cells Xl = 0)) ∨ cells X2 < cells Xl) := by
  rcases h with ⟨hb, he⟩ | ⟨hb, rfl, hl⟩
  · refine ⟨L', Xl, hp, hne, ?_, Or.inl ⟨rfl, rfl, fun h => by rw [hb] at h; cases h⟩⟩
    rw [he]; exact SameCells.refl _
  · by_cases hc : cells Xl = 0
    · refine ⟨[2], Xl, hp, hne, ?_, Or.inl ⟨rfl, rfl, fun _ => hc⟩⟩
      show SameCells (1 :: 1 :: l') (1 :: 1 :: 0 :: 0 :: Xl)
      refine SameCells.cons _ (SameCells.cons _ (same_blank ?_ (cells_0_zero (cells_0_zero hc))))
      rcases hl with rfl | rfl
      · exact hc
      · exact cells_0_zero hc
    · rcases hl with rfl | rfl
      · obtain ⟨L2, X2, h1, h2, h3, _, h5⟩ := pL l' 2 (by omega)
        exact ⟨L2, X2, h1, h2, h3, Or.inr (h5 hc)⟩
      · match Xl, hc with
        | [], hc => exact absurd rfl hc
        | 0 :: X, hc =>
          exact ⟨[2], X, hp, hne, SameCells.refl _, Or.inr (cells_0_lt hc)⟩
        | 1 :: X, _ =>
          obtain ⟨L3, X3, h1, _, h3, h4, _⟩ := pL X 1 (Nat.le_refl _)
          refine ⟨2 :: L3, X3, ?_, List.cons_ne_nil _ _, ((h3.cons 0).cons 1).cons 1, Or.inr ?_⟩
          · intro r hr
            rcases List.mem_cons.1 hr with rfl | hr
            · omega
            · exact h1 r hr
          · rw [cells_1]; omega

/-- Where the right pass reached the right junk, the right word is read again. -/
theorem rightRes (Xr : List Sym) (R' : List Gp) :
    ∃ R2 X2, SameCells (wpre R' (1 :: Xr)) (wpre R2 (1 :: 0 :: 0 :: 0 :: X2)) ∧
      ((R2 = R' ∧ X2 = Xr ∧ cells Xr = 0) ∨ cells X2 < cells Xr) := by
  by_cases hc : cells Xr = 0
  · exact ⟨R', Xr, same_wpre R'
      ((same_blank hc (cells_0_zero (cells_0_zero (cells_0_zero hc)))).cons 1),
      Or.inl ⟨rfl, rfl, hc⟩⟩
  · obtain ⟨R3, X3, h1, _, h3⟩ := pR Xr
    refine ⟨R' ++ R3, X3, ?_, Or.inr (h3 hc)⟩
    rw [wpre_append]
    exact same_wpre R' h1

/-- Whether the right pass reaches the right junk. -/
def tR (L : List Nat) (R : List Gp) : Bool := (rp L R).2.isEmpty

/-- Whether the left pass reaches the left junk. -/
def tL (L : List Nat) (R : List Gp) : Bool := lpT 0 (rp L R).1

/-- One bounce: the left turn after it is `next`'s, with the same junk, unless a pass reached
junk that is not blank, and then the junk has fewer cells. -/
theorem zbounce (Xl Xr : List Sym) (L : List Nat) (R : List Gp) (hp : Pos L) (hne : L ≠ [])
    (ih : ∀ L2 R2 Xl2 Xr2, Pos L2 → L2 ≠ [] → cells Xl2 + cells Xr2 < cells Xl + cells Xr →
      Zc L2 R2 Xl2 Xr2)
    (hm : ∀ L' R', next L R = some (L', R') → (tL L R = true → cells Xl = 0) →
      (tR L R = true → cells Xr = 0) → Zc L' R' Xl Xr) : Zc L R Xl Xr := by
  obtain ⟨y, hy⟩ := wpre_one R (0 :: 0 :: 0 :: Xr)
  unfold Zc
  rw [hy]
  apply dr1
  have hr := rpm Xl Xr R L hne
  rw [hy] at hr
  apply hr
  have hp1 : Pos (rp L R).1 := pos_rp L R hp
  have hne1 : (rp L R).1 ≠ [] := rp_ne L R hne
  have hnx : next L R = lp 0 (rp L R).1 (acc0 (rp L R).2) := rfl
  unfold tL tR at hm
  rw [hnx] at hm
  generalize rp L R = q at hp1 hne1 hm ⊢
  obtain ⟨L1, R1⟩ := q
  match R1, hm with
  | [], hm =>
    show Ar (cL L1 (0 :: Xl)) (1 :: wpre [.o] (1 :: Xr))
    rw [← subc_zero L1]
    apply lpm Xl (1 :: Xr) 0 L1 [.o] hp1 (by omega) (fun h => absurd h (by decide))
    cases hX : lpX 0 L1 Xl [.o] with
    | none => trivial
    | some p =>
      obtain ⟨l', R'⟩ := p
      obtain ⟨L', hlp, hcase⟩ := lpX_some Xl 0 L1 [.o] l' R' hX
      show Dr (1 :: 1 :: l') (wpre R' (1 :: Xr))
      obtain ⟨L2, X2, hp2, hne2, hs2, hl2⟩ :=
        leftRes Xl L' l' _ (pos_lp _ _ _ _ _ hp1 hlp) (lp_ne _ _ _ _ _ hlp) hcase
      obtain ⟨R2, X3, hs3, hr3⟩ := rightRes Xr R'
      apply dr_same hs2 hs3
      rcases hl2 with ⟨rfl, rfl, htl⟩ | hlt
      · rcases hr3 with ⟨rfl, rfl, hc⟩ | hrt
        · exact hm L2 R2 hlp htl (fun _ => hc)
        · exact ih _ _ _ _ hp2 hne2 (by omega)
      · rcases hr3 with ⟨rfl, rfl, _⟩ | hrt
        · exact ih _ _ _ _ hp2 hne2 (by omega)
        · exact ih _ _ _ _ hp2 hne2 (by omega)
  | .w :: S, hm =>
    show Ar (cL L1 (0 :: Xl)) (1 :: wpre S (1 :: 0 :: 0 :: 0 :: Xr))
    rw [← subc_zero L1]
    apply lpm Xl (1 :: 0 :: 0 :: 0 :: Xr) 0 L1 S hp1 (by omega) (fun h => absurd h (by decide))
    cases hX : lpX 0 L1 Xl S with
    | none => trivial
    | some p =>
      obtain ⟨l', R'⟩ := p
      obtain ⟨L', hlp, hcase⟩ := lpX_some Xl 0 L1 S l' R' hX
      show Dr (1 :: 1 :: l') (wpre R' (1 :: 0 :: 0 :: 0 :: Xr))
      obtain ⟨L2, X2, hp2, hne2, hs2, hl2⟩ :=
        leftRes Xl L' l' _ (pos_lp _ _ _ _ _ hp1 hlp) (lp_ne _ _ _ _ _ hlp) hcase
      apply dr_same hs2 (SameCells.refl _)
      rcases hl2 with ⟨rfl, rfl, htl⟩ | hlt
      · exact hm L2 R' hlp htl (fun h => by cases h)
      · exact ih _ _ _ _ hp2 hne2 (by omega)
  | .o :: _, _ => trivial
  | .t :: _, _ => trivial

/-! ## The clean bouncer -/

theorem rp_clean : ∀ (k : Nat) (L : List Nat),
    rp (2 :: L) (cleanR k) = (List.replicate (k + 1) 4 ++ L, [])
  | 0, _ => rfl
  | k + 1, L => by
    show rp (2 :: 4 :: L) (cleanR k) = _
    rw [rp_clean k (4 :: L), List.replicate_succ' (n := k + 1), List.append_assoc]
    rfl

theorem lpT_four : ∀ n, lpT 0 (List.replicate n 4) = true
  | 0 => rfl
  | n + 1 => lpT_four n

theorem tL_clean (k : Nat) : tL [2] (cleanR k) = true := by
  unfold tL
  rw [rp_clean k [], List.append_nil]
  exact lpT_four (k + 1)

theorem tR_clean (k : Nat) : tR [2] (cleanR k) = true := by
  unfold tR
  rw [rp_clean k []]
  rfl

/-- The right classes of the clean bouncer's words: the fixed point 2 of reading `1 0 1 0 0`. -/
theorem classR_clean : ∀ k, machineClosed.classR (wpre (cleanR k) [1, 0, 0, 0]).tail = 2
  | 0 => by decide +kernel
  | k + 1 => by
    obtain ⟨y, hy⟩ := wpre_one (cleanR k) [0, 0, 0]
    have ih : machineClosed.classR y = 2 := by
      have := classR_clean k
      rw [hy] at this
      exact this
    show machineClosed.classR (0 :: 1 :: 0 :: 0 :: wpre (cleanR k) [1, 0, 0, 0]) = 2
    rw [hy]
    show machineClosed.dR (machineClosed.dR (machineClosed.dR (machineClosed.dR
      (machineClosed.dR (machineClosed.classR y) 1) 0) 0) 1) 0 = 2
    rw [ih]
    decide +kernel

/-- The clean bouncer at a left turn, with blank junk, is in the closed set. -/
theorem clean_base (k : Nat) {Xl Xr : List Sym} (hl : cells Xl = 0) (hr : cells Xr = 0) :
    Zc [2] (cleanR k) Xl Xr := by
  apply dr_same (l2 := [1, 1, 0, 0]) (w2 := wpre (cleanR k) [1, 0, 0, 0])
    (same_app [1, 1, 0, 0] (same_blank hl rfl))
    (same_wpre (cleanR k) (same_app [1, 0, 0, 0] (same_blank hr rfl)))
  obtain ⟨y, hy⟩ := wpre_one (cleanR k) [0, 0, 0]
  have hc : machineClosed.classR y = 2 := by
    have := classR_clean k
    rw [hy] at this
    exact this
  rw [hy]
  apply g_marked
  show machineClosed.nonhalt (machineClosed.classL ([1, 1, 0, 0] : List Sym)) 3 1
    (machineClosed.classR y) = true
  rw [hc]
  decide +kernel

/-! ## Every left turn -/

/-- Every left turn with positive runs, by induction on the cells of its junk: for fixed junk,
`settles` applies, since a bounce is `next` until it shrinks the junk. -/
theorem zc_all (n : Nat) : ∀ Xl Xr, cells Xl + cells Xr = n →
    ∀ (L : List Nat) (R : List Gp), Pos L → L ≠ [] → Zc L R Xl Xr := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro Xl Xr hn
  have ih' : ∀ L2 R2 Xl2 Xr2, Pos L2 → L2 ≠ [] → cells Xl2 + cells Xr2 < cells Xl + cells Xr →
      Zc L2 R2 Xl2 Xr2 :=
    fun L2 R2 Xl2 Xr2 hp hne hlt => ih _ (by omega) Xl2 Xr2 rfl L2 R2 hp hne
  intro L R hp hne
  refine settles (P := fun L R => Pos L → L ≠ [] → Zc L R Xl Xr) ?_ ?_ ?_ L R hp hp hne
  · intro L R L' R' hnx hP hp hne
    refine zbounce Xl Xr L R hp hne ih' (fun L2 R2 h2 _ _ => ?_)
    rw [hnx] at h2
    obtain ⟨⟩ := h2
    exact hP (T3Model.pos_next hp hnx) (lp_ne _ _ _ _ _ hnx)
  · intro L R hnx hp hne
    refine zbounce Xl Xr L R hp hne ih' (fun L2 R2 h2 _ _ => ?_)
    rw [hnx] at h2
    cases h2
  · intro k _ _
    by_cases hb : cells Xl = 0 ∧ cells Xr = 0
    · exact clean_base k hb.1 hb.2
    · refine zbounce Xl Xr [2] (cleanR k) (by intro r hr; simp at hr; omega) (List.cons_ne_nil _ _)
        ih' (fun _ _ _ htl htr => absurd ⟨htl (tL_clean k), htr (tR_clean k)⟩ hb)

/-- Every left turn with a 1 under `D`. -/
theorem main_Z (l w : List Sym) : Dr (1 :: 1 :: l) (1 :: w) := by
  obtain ⟨L, Xl, hp, hne, hs1, _, _⟩ := pL l 2 (by omega)
  obtain ⟨R, Xr, hs2, _, _⟩ := pR w
  exact dr_same hs1 hs2 (zc_all _ Xl Xr rfl L R hp hne)

/-- A left turn with a 0 under `D`: the left pass starts there and ends at a left turn with a 1
under `D`. -/
theorem z0 (l w : List Sym) : Dr (1 :: 1 :: l) (0 :: w) := by
  apply dr0
  show Ar (1 :: l) (1 :: wpre [] (1 :: w))
  obtain ⟨L, X, hp, _, hs, _, _⟩ := pL l 1 (Nat.le_refl _)
  apply ar_same hs
  rw [← subc_zero L]
  apply lpm X (1 :: w) 0 L [] hp (by omega) (fun h => absurd h (by decide))
  cases hX : lpX 0 L X [] with
  | none => trivial
  | some p =>
    obtain ⟨l', R'⟩ := p
    show Dr (1 :: 1 :: l') (wpre R' (1 :: w))
    obtain ⟨y, hy⟩ := wpre_one R' w
    rw [hy]
    exact main_Z l' y

theorem z_all (l w : List Sym) : Dr (1 :: 1 :: l) w := by
  match w with
  | [] => exact dr_nil _ (z0 l [])
  | 0 :: w => exact z0 l w
  | 1 :: w => exact main_Z l w

/-- Every configuration with `A` on a 1: the left pass ends at a left turn or halts. -/
theorem a_all (l r : List Sym) : Ar l (1 :: r) := by
  obtain ⟨L, X, hp, hs⟩ := pL0 l
  apply ar_same hs
  show Ar (cL L (0 :: X)) (1 :: wpre [] r)
  rw [← subc_zero L]
  apply lpm X r 0 L [] hp (by omega) (fun h => absurd h (by decide))
  cases hX : lpX 0 L X [] with
  | none => trivial
  | some p =>
    obtain ⟨l', R'⟩ := p
    exact z_all l' (wpre R' r)

/-! ## The exempt configurations -/

theorem machineExempt_spec : ∀ (a : Fin 14) (q : Fin 4) (s : Fin 2) (b : Fin 18),
    machineExempt a.val q.val s.val b.val = true → q = 0 ∧ s = 1 := by
  decide +kernel

theorem classL_lt (L : List Sym) : machineClosed.classL L < 14 := by
  have hwf := Mitm.wellFormed_of_check machineClosed_check
  obtain ⟨hL, _, hdL, _, _, _⟩ := machineClosed.wellFormed_spec 2 hwf
  exact machineClosed.classL_lt hL hdL L

theorem classR_lt (r : List Sym) : machineClosed.classR r < 18 := by
  have hwf := Mitm.wellFormed_of_check machineClosed_check
  obtain ⟨_, hR, _, hdR, _, _⟩ := machineClosed.wellFormed_spec 2 hwf
  exact machineClosed.classR_lt hR hdR r

/-- Every configuration in an exempt class halts or enters the closed set. -/
theorem exempt_reaches (q : Fin 4) (t : Tape 2)
    (hin : (machineClosed.mark machineExempt).inN q t = true) :
    Rank.Reaches machine (Rank.settled machineClosed) (.running q t) := by
  rw [Mitm.mark_inN] at hin
  obtain ⟨rfl, hs1⟩ :=
    machineExempt_spec ⟨_, classL_lt t.left⟩ q t.head ⟨_, classR_lt t.right⟩ hin
  cases t with
  | mk l hd r =>
    change hd = 1 at hs1
    subst hs1
    exact a_all l r

/-- Run `machine` until it halts or enters the closed set. -/
def decider : Fin 4 → Tape 2 → Bool :=
  Rank.decideOfReaches machineClosed machine
    (Rank.reaches_of_check_exempt machineClosed_check machineRank_check exempt_reaches)

/-- `---0LB_1RC0LC_1RD1LD_1LA0RB` halts from a configuration exactly when `decider` says so. -/
theorem decided_table : MachineDecidedBy machine decider :=
  machine_decided_of_exempt exempt_reaches

/-- `machine` is the table of code 69,905,791, the hole's code in
    `decidability/data/4x2-holes.tsv`. -/
theorem code_eq : machine.code = 69905791 := by decide +kernel

/-- The same theorem for the machine of the hole's code. -/
theorem decided : MachineDecidedBy (TM.ofCode 4 2 69905791) decider := by
  rw [← code_eq, TM.ofCode_code]
  exact decided_table

end Decidability.M4N2.Blocks.T3

#print axioms Decidability.M4N2.Blocks.T3.decided
