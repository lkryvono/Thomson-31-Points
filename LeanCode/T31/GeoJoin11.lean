module
public import T31.Knots11
public import T31.Certificates.GeoJoin.GeoJoin11L0P000
@[expose] public section
noncomputable section
namespace T31.Node.Red
open Cert Node10
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable def common11 := select3 gt_0_0_0_0 gt_0_0_0_1 gt_0_0_0_2 gt_0_0_1_1 gt_0_0_1_2 gt_0_0_2_2 gt_0_1_1_1 gt_0_1_1_2 gt_0_1_2_2 gt_0_2_2_2
theorem common_ok {d : Data} (h : Knots d) : Universal11 d common11 :=
  select3_ok (gv_0_0_0_0 h) (gv_0_0_0_1 h) (gv_0_0_0_2 h) (gv_0_0_1_1 h) (gv_0_0_1_2 h) (gv_0_0_2_2 h) (gv_0_1_1_1 h) (gv_0_1_1_2 h) (gv_0_1_2_2 h) (gv_0_2_2_2 h)
end T31.Node.Red
end
