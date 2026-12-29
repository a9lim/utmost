import Decidability.M4N2.Counters.NestedAT2O1Data

/-! # AT2, 1-ending half: closures of `0^5 1 00 111` (Gemini's Theorem C), with no help from Theorem A

Each is one evaluation in the kernel (`decide +kernel`). -/

namespace Decidability.M4N2.Counters.NestedAT2

set_option maxHeartbeats 0

theorem o1_s5 : closeT 28 80 (pfx s5 .all) K10 = true := by decide +kernel

end Decidability.M4N2.Counters.NestedAT2
