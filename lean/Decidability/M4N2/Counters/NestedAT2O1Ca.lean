import Decidability.M4N2.Counters.NestedAT2O1Data

/-! # AT2, 1-ending half: closures of the four suffixes before the `G^3` identity, and `00 1^4`

Each is one evaluation in the kernel (`decide +kernel`). -/

namespace Decidability.M4N2.Counters.NestedAT2

set_option maxHeartbeats 0

theorem o1_s1 : closeT 23 80 (pfx s1 .all) K0 = true := by decide +kernel

theorem o1_s2 : closeT 23 80 (pfx s2 .all) K1 = true := by decide +kernel

theorem o1_s3 : closeT 23 80 (pfx s3 .all) K2 = true := by decide +kernel

theorem o1_s4 : closeT 23 80 (pfx s4 .all) K3 = true := by decide +kernel

theorem o1_z14 : closeT 23 80 (pfx z14 .all) K5 = true := by decide +kernel

end Decidability.M4N2.Counters.NestedAT2
