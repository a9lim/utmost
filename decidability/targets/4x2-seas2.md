# (4, 2): seas follow-up, S4, S2, S3 (2026-12-29)

Fresh eyes on the three mark-in-a-sea holes the seas lane left open (`4x2-seas.md` §2-§4; S1 is
closed there). Scripts in `../docket4x2/seas/` (new ones prefixed `s4b`, `s2b`, `s3b`).

Marks: [ran], [hand], [read], [lean], [open], [dead].

## Collatz watch

Nothing yet.

## Log

### 1. S4: the measure is two-level, and it is short [hand, ran]

Notation as in `4x2-seas.md` §2: `r` the word beyond the cluster (nearest first, trimmed), the
bounce `T` reads units `Z = 000`, `B_a = 1^a 010` up to the first terminal `T_b = 1^b 00` and
rewrites `Z → Z`, `B_a → 1 0^(a+2)`, `T_b → 1 0^(b-1) 1`, `s` untouched. Recursively:
`T(000 x) = 000 T(x)`, `T(1^a 010 x) = 1 0^(a+2) T(x)`, `T(1^b 00 s) = 1 0^(b-1) 1 s`.

**Near bounces shrink, far bounces land in a small language.** A *near* bounce (the terminal's
`00` inside the support) gives `|T r| = |r| - 1` exactly: the trimmed word keeps its last 1 and
loses one cell. A *far* bounce (`r = U… 1^b`, the `00` in the blanks) gives `|T r| = |r| + 1`,
and its image is the whole word rewritten, so it lies in

    I = (000 | 1 0^(a+2))* 1 0^h 1      (a, h ≥ 0)

isolated 1s with gaps at least 2, except the last gap. That's the whole difficulty: `|r|` is a
measure until a far bounce, and after one the word is an `I`-word, whose first bounces are forced.

**On `I`-words, `ν(w) = 2|w| + [g ∈ {2, 3}]` falls from one far image to the next**, `g` the gap
after the first 1 (leading `000`s are inert, `T(000 x) = 000 T(x)`). From `w = Z^j 1 0^g 1 X`:

- `g ≥ 4`: `T_1` then `T_2`, both near: `Z^j 101 0^(g-4) 1 X`, two cells shorter. Any later far
  image has length at most `|w| - 1`, so `ν ≤ 2|w| - 1`.
- `g = 3`: `T_1` (near) gives `Z^j 11 0 1 X`; if the next bounce is far it parses `B_2` first, so
  its image is `Z^j 1 0000 T(…)`, length `|w|`, gap at least 4: `ν = 2|w| < 2|w| + 1`. Later far
  images are shorter.
- `g = 2`, `X = 0^k 1 …`, `k ≥ 2`: `T_1`, `T_3`, both near, two cells shorter. `X = 0 1 0 Y`:
  `Z^j 111 010 Y`, whose far image is `Z^j 1 0^5 T(Y)`, `ν = 2|w|`. `X = 01`: escape.
  `X = 1` (`w = 10011`): `1111 → 10001 → 1101 →` escape. `X` empty: `1001`, the clean bouncer.
- `g = 1` (`101`): escape. `g = 0` (`11`): `→ 101 →` escape.

So two inductions: on `|r|` through near bounces (given every `I`-word of length at most `|r|`
settles), then strong induction on `ν` over `I`. Checked on every `I`-word up to 20 cells
(`ν` falls on every return except `1001`, `Z1001` (the bouncer), `11`, `Z11`, `10011`, `Z10011`,
the special cases above). Why the old candidates failed: a far bounce is paid for by the
structure of the next `I`-word, not by anything local in the current one.

