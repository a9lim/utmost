import Decidability.M4N2.Counters.NestedAT2O2Data

/-! # AT2, 0-ending half: the excursions of the light classes, the splits, and the short words

Each is one evaluation in the kernel (`decide +kernel`). -/

namespace Decidability.M4N2.Counters.NestedAT2

set_option maxHeartbeats 0

theorem o2_exc0 : exc 40 [(0, 0, ofList (leavesC 0))] = true := by decide +kernel

theorem o2_exc1 : exc 40 [(1, 0, ofList (leavesC 1))] = true := by decide +kernel

theorem o2_exc2 : exc 40 [(2, 0, ofList (leavesC 2))] = true := by decide +kernel

theorem o2_exc4 : exc 40 [(4, 0, ofList (leavesC 4))] = true := by decide +kernel

theorem o2_exc6 : exc 40 [(6, 0, ofList (leavesC 6))] = true := by decide +kernel

theorem o2_exc7 : exc 40 [(7, 0, ofList (leavesC 7))] = true := by decide +kernel

theorem o2_cov0 : cov (ofList (leavesC 0)) (innerC 0) 30 [true] = true := by decide +kernel

theorem o2_cov1 : cov (ofList (leavesC 1)) (innerC 1) 30 [true] = true := by decide +kernel

theorem o2_cov2 : cov (ofList (leavesC 2)) (innerC 2) 30 [true] = true := by decide +kernel

theorem o2_cov3 : cov (ofList (leavesC 3)) (innerC 3) 30 [true] = true := by decide +kernel

theorem o2_cov4 : cov (ofList (leavesC 4)) (innerC 4) 30 [true] = true := by decide +kernel

theorem o2_cov5 : cov (ofList (leavesC 5)) (innerC 5) 30 [true] = true := by decide +kernel

theorem o2_cov6 : cov (ofList (leavesC 6)) (innerC 6) 30 [true] = true := by decide +kernel

theorem o2_cov7 : cov (ofList (leavesC 7)) (innerC 7) 30 [true] = true := by decide +kernel

theorem o2_inner0 : (innerC 0).all (fun u => isStop ((Xr u).bind (tgt 0))) = true := by
  decide +kernel

theorem o2_inner1 : (innerC 1).all (fun u => isStop ((Xr u).bind (tgt 1))) = true := by
  decide +kernel

theorem o2_inner2 : (innerC 2).all (fun u => isStop ((Xr u).bind (tgt 2))) = true := by
  decide +kernel

theorem o2_inner3 : (innerC 3).all (fun u => isStop ((Xr u).bind (tgt 3))) = true := by
  decide +kernel

theorem o2_inner4 : (innerC 4).all (fun u => isStop ((Xr u).bind (tgt 4))) = true := by
  decide +kernel

theorem o2_inner5 : (innerC 5).all (fun u => isStop ((Xr u).bind (tgt 5))) = true := by
  decide +kernel

theorem o2_inner6 : (innerC 6).all (fun u => isStop ((Xr u).bind (tgt 6))) = true := by
  decide +kernel

theorem o2_inner7 : (innerC 7).all (fun u => isStop ((Xr u).bind (tgt 7))) = true := by
  decide +kernel

end Decidability.M4N2.Counters.NestedAT2
