import Decidability.M4N2.Counters.NestedAT2O1Data

/-! # AT2, 1-ending half: closures of `1^5` and the three suffixes Gemini closed after the `G^3` identity

Each is one evaluation in the kernel (`decide +kernel`). -/

namespace Decidability.M4N2.Counters.NestedAT2

set_option maxHeartbeats 0

theorem o1_p1 : closeT 23 80 (pfx p1 .all) K6 = true := by decide +kernel

theorem o1_p2 : closeT 23 80 (pfx p2 .all) K7 = true := by decide +kernel

theorem o1_p3 : closeT 23 80 (pfx p3 .all) K8 = true := by decide +kernel

theorem o1_p4 : closeT 23 80 (pfx p4 .all) K9 = true := by decide +kernel

end Decidability.M4N2.Counters.NestedAT2
