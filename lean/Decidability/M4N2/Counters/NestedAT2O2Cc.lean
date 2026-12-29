import Decidability.M4N2.Counters.NestedAT2O2Data

/-! # AT2, 0-ending half: the excursions of class 5 (`(t - 3) mod 6 = 3`)

Each is one evaluation in the kernel (`decide +kernel`). -/

namespace Decidability.M4N2.Counters.NestedAT2

set_option maxHeartbeats 0

theorem o2_exc5 : exc 40 [(5, 0, ofList (leavesC 5))] = true := by decide +kernel

end Decidability.M4N2.Counters.NestedAT2
