import Utmost.Cell
import Utmost.Route

/-!
# The decider of a class table, with no proof in it

`Cell.decide` takes a `Family`, which carries its soundness proof, so
`#print axioms` on a decider built with it lists the axioms of those proofs,
though nothing the decider computes rests on them. The audit of a cell reads
that list. `Cell.decideRoutes` is the same decider over a list of routes
(`Utmost/Route.lean`: a test and a decider, no proof), and
`Cell.decide_eq_decideRoutes` says it is the same function as `Cell.decide`
over the union of a list of families whenever the routes are those families
in their order (`Route.Matches`). `Cell.decidedBy_routes` carries a class
theorem over, so a class states its decider with `decideRoutes` and proves it
with the table as before.

This is a module of its own because the chunks of a class table import
`Utmost/Cell.lean` and `Utmost/Family.lean`, and Lake checks a chunk again
when anything it imports changes.
-/

namespace Utmost

namespace Route

variable {m n : Nat} [NeZero n]

/-- The routes are the families of the list, in its order, with their proofs
    left out: the same tests and the same deciders. -/
def Matches : List (Route m n) → List (Family m n) → Prop
  | [], fs => fs = []
  | R :: L, fs =>
    match fs with
    | [] => False
    | F :: rest => (R.test = F.test ∧ R.decide = F.decide) ∧ Matches L rest

/-- Matching routes accept what the union of the families accepts. -/
theorem accepts_eq : ∀ {L : List (Route m n)} {fs : List (Family m n)}, Matches L fs →
    ∀ M, accepts L M = (Cell.anyFamily fs).test M
  | [], _, h, _ => by
    have h' : _ = [] := h
    rw [h']
    rfl
  | _ :: _, [], h, _ => False.elim h
  | R :: L, F :: fs, h, M => by
    have h' : (R.test = F.test ∧ R.decide = F.decide) ∧ Matches L fs := h
    show (R.test M || accepts L M) = (F.test M || (Cell.anyFamily fs).test M)
    rw [h'.1.1, accepts_eq h'.2 M]

/-- And the first of them that accepts a machine answers as the union does. -/
theorem first_eq : ∀ {L : List (Route m n)} {fs : List (Family m n)}, Matches L fs →
    ∀ M q t, first L (fun _ _ _ => false) M q t = (Cell.anyFamily fs).decide M q t
  | [], _, h, _, _, _ => by
    have h' : _ = [] := h
    rw [h']
    rfl
  | _ :: _, [], h, _, _, _ => False.elim h
  | R :: L, F :: fs, h, M, q, t => by
    have h' : (R.test = F.test ∧ R.decide = F.decide) ∧ Matches L fs := h
    show (bif R.test M then R.decide M q t else first L (fun _ _ _ => false) M q t) =
      (if F.test M then F.decide M q t else (Cell.anyFamily fs).decide M q t)
    rw [h'.1.1, h'.1.2, first_eq h'.2 M q t]
    cases F.test M <;> rfl

end Route

namespace Cell

/-- `decideFuel` over a list of routes in place of a family. -/
def decideFuelRoutes {m n : Nat} [NeZero m] [NeZero n] (syms : List (Symmetry m n))
    (L : List (Route m n)) (cert : Nat → Option Cert)
    (proved : Nat → Option (Fin m → Tape n → Bool)) :
    Nat → TM m n → Fin m → Tape n → Bool
  | 0, _, _, _ => false
  | fuel + 1, M, q, t =>
    match hasHaltTransB M with
    | false => false
    | true =>
      match Route.accepts L M with
      | true => Route.first L (fun _ _ _ => false) M q t
      | false =>
        match syms.find? (fun g => lowers g M) with
        | some g =>
          decideFuelRoutes syms L cert proved fuel (g.onTM M) (g.states.toFun q) (g.onTape t)
        | none =>
          match cert M.code with
          | some C => Rank.decide C.closed C.rank M q t
          | none =>
            match proved M.code with
            | some d => d q t
            | none => false

/-- The decider of a class from its symmetries, a list of routes, its table
    of certificates and its table of deciders: `Cell.decide` with the family
    given as its tests and deciders alone. -/
def decideRoutes {m n : Nat} [NeZero m] [NeZero n] (syms : List (Symmetry m n))
    (L : List (Route m n)) (cert : Nat → Option Cert)
    (proved : Nat → Option (Fin m → Tape n → Bool))
    (M : TM m n) (q : Fin m) (t : Tape n) : Bool :=
  decideFuelRoutes syms L cert proved (M.code + 1) M q t

private theorem decideFuel_eq_routes {m n : Nat} [NeZero m] [NeZero n]
    (syms : List (Symmetry m n)) {L : List (Route m n)} {fs : List (Family m n)}
    (h : Route.Matches L fs) (cert : Nat → Option Cert)
    (proved : Nat → Option (Fin m → Tape n → Bool)) :
    ∀ (fuel : Nat) (M : TM m n) (q : Fin m) (t : Tape n),
      decideFuel syms (anyFamily fs) cert proved fuel M q t =
        decideFuelRoutes syms L cert proved fuel M q t
  | 0, _, _, _ => rfl
  | fuel + 1, M, q, t => by
    rw [decideFuel, decideFuelRoutes, Route.accepts_eq h M, Route.first_eq h M q t]
    cases hasHaltTransB M with
    | false => rfl
    | true =>
      cases (anyFamily fs).test M with
      | true => rfl
      | false =>
        cases syms.find? (fun g => lowers g M) with
        | none => rfl
        | some g => exact decideFuel_eq_routes syms h cert proved fuel _ _ _

/-- Routes that match a list of families give the decider that the union of
    the families gives. -/
theorem decide_eq_decideRoutes {m n : Nat} [NeZero m] [NeZero n] (syms : List (Symmetry m n))
    {L : List (Route m n)} {fs : List (Family m n)} (h : Route.Matches L fs)
    (cert : Nat → Option Cert) (proved : Nat → Option (Fin m → Tape n → Bool)) :
    decide syms (anyFamily fs) cert proved = decideRoutes syms L cert proved :=
  funext fun M => funext fun q => funext fun t =>
    decideFuel_eq_routes syms h cert proved (M.code + 1) M q t

/-- A class theorem for `Cell.decide` over the union of a list of families
    is one for `Cell.decideRoutes` over routes that match them. -/
theorem decidedBy_routes {m n : Nat} [NeZero m] [NeZero n] {syms : List (Symmetry m n)}
    {L : List (Route m n)} {fs : List (Family m n)} (h : Route.Matches L fs)
    {cert : Nat → Option Cert} {proved : Nat → Option (Fin m → Tape n → Bool)}
    (hd : DecidedBy (decide syms (anyFamily fs) cert proved)) :
    DecidedBy (decideRoutes syms L cert proved) :=
  decide_eq_decideRoutes syms h cert proved ▸ hd

end Cell

end Utmost
