import Decidability.M4N2.Counters.NestedAT2O1Data

/-! # AT2, 1-ending half: closures of Gemini's Corollary B and Links 1 to 6, each as a direct closure

Each is one evaluation in the kernel (`decide +kernel`). -/

namespace Decidability.M4N2.Counters.NestedAT2

set_option maxHeartbeats 0

theorem o1_cb : closeT 23 80 (pfx cb .all) K11 = true := by decide +kernel

theorem o1_l1 : closeT 23 80 (pfx l1 .all) K12 = true := by decide +kernel

theorem o1_l2 : closeT 23 80 (pfx l2 .all) K13 = true := by decide +kernel

theorem o1_l3 : closeT 23 80 (pfx l3 .all) K14 = true := by decide +kernel

theorem o1_l4 : closeT 23 80 (pfx l4 .all) K15 = true := by decide +kernel

theorem o1_l5 : closeT 23 80 (pfx l5 .all) K16 = true := by decide +kernel

theorem o1_l6 : closeT 23 80 (pfx l6 .all) K17 = true := by decide +kernel

end Decidability.M4N2.Counters.NestedAT2
