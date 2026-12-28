import Decidability.M4N2.CheckRoutes
import Utmost.Enumerate
import Utmost.Trail
import Utmost.Walk

/-!
# What a table of the core is filed with

A table of the walk of `Utmost/Enumerate.lean` that no route is asked about
passes by a witness, which the kernel checks. The kinds, for two symbols and
any number of states:

- `rank`: a certificate of `Utmost/Cell.lean`, a closed set and a rank.
- `typed`, `carry`, `sweep`: the tables that the routes of those names search
  for, written out. The route's test searches and then checks; here the
  kernel only checks (`Typed.testC`, `Carry.testC`, `Sweeper.certB`), which
  is some twenty times less work for `typed`. `carry` and `sweep` are checked
  with the bounds of their routes. `typed` names its bounds, the cells and
  the steps of `Typed.testC`, so the typings of `typed` (32 and 4,096), of
  `typed-wide` (64 and 16,384) and of any later search are all this one
  kind.
- `trail`, `walk`: certificates of the two families that take most of the
  core no route accepts, `Utmost/Trail.lean` and `Utmost/Walk.lean`. Their
  certificates come from outside (`trailcert.py`, `walkcert.py` under
  `decidability/docket4x2/`); `Trail.check` and `Walk.check` are the kernel's
  checks. `Walk.decide` takes the proof of the check, so the decider of a
  `walk` witness asks the check again (`if h : … then … else`), which costs
  the decider one check and the kernel nothing.
- `filed`: the machine has a theorem of its own, filed under its code in a
  list `proved`.
- `thm`: the machine has a theorem of its own, carried in the witness: its
  code, a decider and the proof that the decider is right for the machine of
  that code (`Witness.ofThm` makes one from a theorem about a machine). The
  check only compares codes. Unlike `filed`, nothing about the theorem is in
  `kind`, so a theorem that arrives later changes the one chunk whose table
  it is for, and the chunk imports the theorem's module itself.
- `via`: the witness is for another machine of the orbit, the image of the
  table under the relabelling of states `st` (with inverse `stInv`) and, with
  `flip`, the reflection. The kernel computes the image's code and checks
  the witness there, so a certificate or a theorem made for any
  representative serves as it is.

`kind proved` packs the check and the decider for `Utmost.Enum.Chunk`, and
`kind_sound` is its theorem.

A route that searches for a certificate and has a check and a theorem for
the certificate alone gets a kind here by one constructor of `Witness`, its
line in `Witness.check`, its line in `Witness.decide` and its case in
`Witness.sound`; the tool `Enum.lean` then needs the search in its list
`wkinds`, under a letter, and a cost.
-/

namespace Decidability.M4N2

open Utmost

variable {m : Nat}

/-- What a table is filed with. -/
inductive Witness (m : Nat) where
  | rank (c : Cell.Cert)
  | typed (D K : Nat) (cL cR : Typed.Cert m 2)
  | carry (mirror : Bool) (j : Nat) (cL : Typed.Cert m 2) (C : Carry.Cert m 2)
  | sweep (c : Sweeper.Cert m 2)
  | trail (c : Trail.Cert m 2)
  | walk (c : Walk.Cert m 2)
  | filed (code : Nat)
  | thm (code : Nat) (d : Fin m → Tape 2 → Bool)
      (h : ∀ [NeZero m] (M : TM m 2), M.code = code → MachineDecidedBy M d)
  | via (st stInv : List Nat) (flip : Bool) (w : Witness m)

section

variable [NeZero m]

/-- The symmetry a `via` names: a relabelling of the states and maybe the
    reflection, the symbols as they are. -/
def Witness.sym (st stInv : List Nat) (flip : Bool) : Symmetry m 2 :=
  Cell.symmetryOfTables m 2 st stInv [0, 1] [0, 1] flip

/-- The check of a witness on a machine. -/
def Witness.check (proved : List (Nat × (Fin m → Tape 2 → Bool))) : Witness m → TM m 2 → Bool
  | .rank c, M => c.check M
  | .typed D K cL cR, M => Typed.testC D K cL cR M
  | .carry mirror j cL C, M =>
    Carry.testC j 32 4096 (2 * m + 2) (Carry.lcmUpTo m) cL C (bif mirror then M.reflect else M)
  | .sweep c, M => Sweeper.certB 72 60000 M c
  | .trail c, M => Trail.check M c
  | .walk c, M => Walk.check M c
  | .filed code, M => Nat.beq M.code code && (Cell.lookupP proved code).isSome
  | .thm code _ _, M => Nat.beq M.code code
  | .via st stInv flip w, M =>
    Enum.force ((Witness.sym st stInv flip).onTM M).code fun c =>
      Witness.check proved w (TM.ofCode m 2 c)

/-- The decider a witness gives. -/
def Witness.decide (proved : List (Nat × (Fin m → Tape 2 → Bool))) :
    Witness m → TM m 2 → Fin m → Tape 2 → Bool
  | .rank c, M => Rank.decide c.closed c.rank M
  | .typed _ K cL cR, M => Typed.decideC K cL cR M
  | .carry mirror j cL C, M => fun q t =>
    bif mirror then
      Carry.decideC j 4096 (2 * m + 2) (Carry.lcmUpTo m) 4096 cL C M.reflect q t.reflect
    else Carry.decideC j 4096 (2 * m + 2) (Carry.lcmUpTo m) 4096 cL C M q t
  | .sweep c, M => Sweeper.decideC 60000 c M
  | .trail c, M => Trail.decide M c
  | .walk c, M => fun q t => if h : Walk.check M c = true then Walk.decide M c h q t else false
  | .filed code, _ =>
    match Cell.lookupP proved code with
    | some d => d
    | none => fun _ _ => false
  | .thm _ d _, _ => d
  | .via st stInv flip w, M => fun q t =>
    Witness.decide proved w ((Witness.sym st stInv flip).onTM M)
      ((Witness.sym (m := m) st stInv flip).states.toFun q)
      ((Witness.sym (m := m) st stInv flip).onTape t)

/-- A witness that passes its check decides its machine. -/
theorem Witness.sound {proved : List (Nat × (Fin m → Tape 2 → Bool))}
    (hproved : Cell.Proved proved) :
    ∀ (w : Witness m) (M : TM m 2), w.check proved M = true →
      MachineDecidedBy M (w.decide proved M)
  | .rank c, M, h => by
    have hC := (Bool.and_eq_true _ _).mp
      (show (c.closed.check M && Rank.check c.closed c.rank M) = true from h)
    exact machineDecidedBy_of_rank hC.1 hC.2
  | .typed _ _ _ _, _, h => Typed.decided_of_certs h
  | .carry true _ _ _, M, h => fun q t =>
    ((Carry.decided_of_certs (G := 4096) h) q t.reflect).trans (haltsFrom_reflect M q t)
  | .carry false _ _ _, _, h => Carry.decided_of_certs h
  | .sweep _, _, h => Sweeper.decided_of_cert h
  | .trail _, _, h => Trail.decided h
  | .walk c, M, h => fun q t => by
    have h' : Walk.check M c = true := h
    show (if h' : Walk.check M c = true then Walk.decide M c h' q t else false) = true ↔ _
    rw [dif_pos h']
    exact Walk.decided h' q t
  | .filed code, M, h => by
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp
      (show (Nat.beq M.code code && (Cell.lookupP proved code).isSome) = true from h)
    show MachineDecidedBy M
      (match Cell.lookupP proved code with
      | some d => d
      | none => fun _ _ => false)
    cases hd : Cell.lookupP proved code with
    | none =>
      rw [hd] at h2
      exact absurd h2 Bool.false_ne_true
    | some d => exact hproved.lookup hd M (Nat.eq_of_beq_eq_true h1)
  | .thm _ _ hd, M, h => hd M (Nat.eq_of_beq_eq_true h)
  | .via st stInv flip w, M, h => by
    have h' : Witness.check proved w
        (TM.ofCode m 2 ((Witness.sym st stInv flip).onTM M).code) = true := by
      have h0 : Enum.force ((Witness.sym st stInv flip).onTM M).code (fun c =>
          Witness.check proved w (TM.ofCode m 2 c)) = true := h
      rw [Enum.force_eq] at h0
      exact h0
    rw [TM.ofCode_code] at h'
    exact machineDecidedBy_of_onTM _ (Witness.sound hproved w _ h')

/-- The witness `thm` for the machine of code `c`, from a theorem about a
    machine of that code. -/
def Witness.ofThm {M₀ : TM m 2} {d : Fin m → Tape 2 → Bool} (h : MachineDecidedBy M₀ d)
    (c : Nat) (hc : M₀.code = c) : Witness m :=
  .thm c d fun _ hM => TM.eq_of_code_eq (hM.trans hc.symm) ▸ h

/-- The witnesses as a kind for the chunks of `Utmost/Enumerate.lean`, with
    `proved` the theorems filed. -/
def kind (proved : List (Nat × (Fin m → Tape 2 → Bool))) : Enum.Kind m 2 (Witness m) :=
  ⟨Witness.check proved, Witness.decide proved⟩

theorem kind_sound {proved : List (Nat × (Fin m → Tape 2 → Bool))}
    (hproved : Cell.Proved proved) : (kind proved).Sound :=
  fun w M h => Witness.sound hproved w M h

end

end Decidability.M4N2
