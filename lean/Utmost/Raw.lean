import Utmost.Cell

/-!
# Families and class deciders without their proofs

A `Family` holds a test, a decider and the proof that the decider is right
where the test passes. A decider built from families mentions those
structures, so `#print axioms` on it lists whatever axioms their proofs use,
though nothing in the decider runs a proof. The audit of a cell reads that
list. So the decider a cell theorem names is stated here over the tests and
the deciders alone.

- `Family.Raw m n` is a test and a decider, with no proof; `Family.raw`
  forgets the proof of a family.
- `Family.Raw.or`, `Family.Raw.empty` and `Family.Raw.any` mirror `Family.or`,
  `Cell.noFamily` and `Cell.anyFamily`, and `Family.raw_or`,
  `Cell.raw_noFamily` and `Cell.raw_anyFamily` say so.
- `Cell.decideRaw` is `Cell.decide` over a raw family, and
  `Cell.decide_eq_decideRaw` says the two are the same function when the raw
  family has the family's test and decider. `Cell.decidedBy_raw` carries a
  class theorem over.

This module is not under `Utmost/Cell.lean` or `Utmost/Family.lean` on
purpose: the chunks of a class table import those two, and Lake checks a
chunk again when anything it imports changes.

There is no raw counterpart of `Family.reduce`. The decider of a machine cut
along a closed set of states (`splitDecide` in `Utmost/Reduce.lean`) takes
the proof for one side as an argument, so it cannot be stated over deciders
alone; its axioms are those of the proofs it is given.
-/

namespace Utmost

namespace Family

/-- A family without its proof: a test on machines and a decider. -/
structure Raw (m n : Nat) [NeZero n] where
  test : TM m n → Bool
  decide : TM m n → Fin m → Tape n → Bool

variable {m n : Nat} [NeZero n]

/-- The test and the decider of a family. -/
def raw (F : Family m n) : Raw m n :=
  ⟨F.test, F.decide⟩

namespace Raw

/-- The machines of either, decided by the first whose test passes. -/
def or (F G : Raw m n) : Raw m n where
  test M := F.test M || G.test M
  decide M q t := if F.test M then F.decide M q t else G.decide M q t

/-- No machine. -/
def empty (m n : Nat) [NeZero n] : Raw m n where
  test _ := false
  decide _ _ _ := false

/-- The machines of any raw family of a list, decided by the first whose test
    passes. -/
def any : List (Raw m n) → Raw m n
  | [] => empty m n
  | F :: rest => F.or (any rest)

end Raw

theorem raw_or (F G : Family m n) : (F.or G).raw = F.raw.or G.raw :=
  rfl

end Family

namespace Cell

theorem raw_noFamily (m n : Nat) [NeZero n] : (noFamily m n).raw = Family.Raw.empty m n :=
  rfl

theorem raw_anyFamily {m n : Nat} [NeZero n] :
    ∀ l : List (Family m n), (anyFamily l).raw = Family.Raw.any (l.map Family.raw)
  | [] => rfl
  | F :: rest => by
    show (F.or (anyFamily rest)).raw = F.raw.or (Family.Raw.any (rest.map Family.raw))
    rw [Family.raw_or, raw_anyFamily rest]

/-- `decideFuel` over a raw family. -/
def decideFuelRaw {m n : Nat} [NeZero m] [NeZero n] (syms : List (Symmetry m n))
    (R : Family.Raw m n) (cert : Nat → Option Cert)
    (proved : Nat → Option (Fin m → Tape n → Bool)) :
    Nat → TM m n → Fin m → Tape n → Bool
  | 0, _, _, _ => false
  | fuel + 1, M, q, t =>
    match hasHaltTransB M with
    | false => false
    | true =>
      match R.test M with
      | true => R.decide M q t
      | false =>
        match syms.find? (fun g => lowers g M) with
        | some g =>
          decideFuelRaw syms R cert proved fuel (g.onTM M) (g.states.toFun q) (g.onTape t)
        | none =>
          match cert M.code with
          | some C => Rank.decide C.closed C.rank M q t
          | none =>
            match proved M.code with
            | some d => d q t
            | none => false

/-- The decider of a class from its symmetries, a raw family, its table of
    certificates and its table of deciders: `Cell.decide` with no proof in
    it. -/
def decideRaw {m n : Nat} [NeZero m] [NeZero n] (syms : List (Symmetry m n))
    (R : Family.Raw m n) (cert : Nat → Option Cert)
    (proved : Nat → Option (Fin m → Tape n → Bool))
    (M : TM m n) (q : Fin m) (t : Tape n) : Bool :=
  decideFuelRaw syms R cert proved (M.code + 1) M q t

private theorem decideFuel_eq_raw {m n : Nat} [NeZero m] [NeZero n]
    (syms : List (Symmetry m n)) (F : Family m n) (R : Family.Raw m n)
    (ht : ∀ M, R.test M = F.test M) (hd : ∀ M, R.decide M = F.decide M)
    (cert : Nat → Option Cert) (proved : Nat → Option (Fin m → Tape n → Bool)) :
    ∀ (fuel : Nat) (M : TM m n) (q : Fin m) (t : Tape n),
      decideFuel syms F cert proved fuel M q t = decideFuelRaw syms R cert proved fuel M q t
  | 0, _, _, _ => rfl
  | fuel + 1, M, q, t => by
    rw [decideFuel, decideFuelRaw, ht M, hd M]
    cases hasHaltTransB M with
    | false => rfl
    | true =>
      cases F.test M with
      | true => rfl
      | false =>
        cases syms.find? (fun g => lowers g M) with
        | none => rfl
        | some g => exact decideFuel_eq_raw syms F R ht hd cert proved fuel _ _ _

/-- A raw family with the test and the decider of `F` gives the decider that
    `F` gives. -/
theorem decide_eq_decideRaw {m n : Nat} [NeZero m] [NeZero n] (syms : List (Symmetry m n))
    (F : Family m n) (R : Family.Raw m n) (ht : ∀ M, R.test M = F.test M)
    (hd : ∀ M, R.decide M = F.decide M) (cert : Nat → Option Cert)
    (proved : Nat → Option (Fin m → Tape n → Bool)) :
    decide syms F cert proved = decideRaw syms R cert proved :=
  funext fun M => funext fun q => funext fun t =>
    decideFuel_eq_raw syms F R ht hd cert proved (M.code + 1) M q t

/-- In particular the family's own raw family. -/
theorem decide_eq_decideRaw_raw {m n : Nat} [NeZero m] [NeZero n] (syms : List (Symmetry m n))
    (F : Family m n) (cert : Nat → Option Cert)
    (proved : Nat → Option (Fin m → Tape n → Bool)) :
    decide syms F cert proved = decideRaw syms F.raw cert proved :=
  decide_eq_decideRaw syms F F.raw (fun _ => rfl) (fun _ => rfl) cert proved

/-- A class theorem for `Cell.decide` is one for `Cell.decideRaw` over a raw
    family with the same test and decider. -/
theorem decidedBy_raw {m n : Nat} [NeZero m] [NeZero n] {syms : List (Symmetry m n)}
    {F : Family m n} {R : Family.Raw m n} (ht : ∀ M, R.test M = F.test M)
    (hd : ∀ M, R.decide M = F.decide M) {cert : Nat → Option Cert}
    {proved : Nat → Option (Fin m → Tape n → Bool)}
    (h : DecidedBy (decide syms F cert proved)) : DecidedBy (decideRaw syms R cert proved) :=
  decide_eq_decideRaw syms F R ht hd cert proved ▸ h

end Cell

end Utmost
