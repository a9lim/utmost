import Upstream.Parity.Enumerate
import Upstream.Halting

/-!
# Simulating an arbitrary binary Turing machine

The register depends only on the source machine. No periodic background is used.
The simulated state and head symbol, the two stacks and the timer all
live on the queue.
-/

-- The compiler selects the queue locally. See Encoding.lean.
set_option linter.concreteInstances false

namespace Upstream.Parity

variable [fmt : Mode]

open List UTMs
open UTMs.Binary13 (Controller)
open UTMs.Binary13.Modulo (convert zero)
open UTMs.Binary14
open UTMs.Binary14.Solo (Control Item control Stores load load_stores)
open UTMs.Binary13.Plan (Storage values)
open UTMs.Binary13.Stack (records)

namespace Stacks

variable {Q : Type} {M : Binary.Machine Q} (D : Kit M)

def items (xs : List Item) := Controller.data (xs.map zero) (Controller.clock D.r)

abbrev stage (s : Control Q) : Controller.State (Control Q × Option Bool) (Item × Bool) :=
  .run (s,none)

/-- Representation at the beginning of a simulated source step. -/
def Represents (c : Binary.Config Q) (z : Utmost.M7N3.Queue) : Prop :=
  ∃ us vs, Stores c us ∧ values vs = items D (records M c us) ∧
    z = Board.state D false (stage (control c)) [] vs

theorem simulates : Utmost.Opt.Simulates M.step tick (Represents D) where
  step := by
    rintro c _ d ⟨us,vs,hu,hv,rfl⟩ hc
    obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp hc
    obtain ⟨us',hu',hg⟩ := step D hu ha
    obtain ⟨vs',hv',h⟩ := hg false vs hv
    exact ⟨_,⟨us',vs',hu',hv',rfl⟩,h⟩
  stop := by
    rintro c _ ⟨us,vs,hu,hv,rfl⟩ hc
    have hh : M.table c.state c.tape.read = none := Option.map_eq_none_iff.mp hc
    have h : (convert (Solo.machine M)).stop (control c,none) = true := by
      simp [convert,Solo.machine,Solo.stop,Solo.control,hh]
    exact Timer.halt D _ _ h false vs hv

def payload (c : Binary.Config Q) :=
  D.write (Board.row D.r (stage (control c)) []
    ((items D (records M c (load c))).map (fun x => (x,0))))

def commands := D.program.part false ++ D.program.part true

theorem initial (c : Binary.Config Q) : Represents D c (commands D,payload D c) := by
  refine ⟨load c,(items D (records M c (load c))).map (fun x => (x,0)),load_stores _,?_,rfl⟩
  rw [values,map_map]
  exact map_id _

end Stacks

def kit {Q : Type} [DecidableEq Q] (M : Binary.Machine Q) : Stacks.Kit M := by
  let : Listing (Control Q) := ⟨(Solo.machine M).states,(Solo.machine M).covers⟩
  let : Listing Item := ⟨(Solo.machine M).values,(Solo.machine M).contains⟩
  exact compile (Board.rule (convert (Solo.machine M)).plan)

end Upstream.Parity
