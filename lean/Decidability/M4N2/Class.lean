import Decidability.M4N2.ByCore
import Generated.M4N2Core.Closed

/-!
# The class (4, 2), once its table leaves nothing open

`lean/Enum.lean` writes `Generated.M4N2Core.Closed`, with the equation that
no chunk of `Generated.M4N2Core` is a gap or lists a hole, only when that is
so: every table of the walk passes by a route, a witness or a theorem. Until
then this module does not build, which is how it should be. Once it does,
`decidedBy` is the theorem of the class, with nothing assumed.

Not part of the default build: `lake build M4N2Class`, after the commands
in `decidability/targets/4x2-enumeration.md`, section 7.
-/

namespace Decidability.M4N2.ByCore

/-- **Halting is decidable for the class (4, 2).** -/
theorem decidedBy :
    Utmost.DecidedBy (Decidability.M4N2.decide Decidability.M3N2.ByCore.decide
      Decidability.M3N2.ByCore.decidedBy c4) :=
  decidedBy_of_closed Generated.M4N2Core.closed

end Decidability.M4N2.ByCore

#print axioms Decidability.M4N2.ByCore.decidedBy
