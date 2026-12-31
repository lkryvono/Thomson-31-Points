module
public import T31.QuadPatchCost

@[expose] public section
noncomputable section
namespace T31.Quad
open CaseGeometry Face

theorem sufficient :
    Two.U + (31 * rd qp.q - 2*rd qp.nu) * (2*Real.pi) <
    base + (2*rd kind0.L + 4*rd kind1.L + 48*rd kind2.L + 4*rd kind3.L) := by
  norm_num [rd,qp,scale,base,cn,Two.sumI,Two.U,kind0,kind1,kind2,kind3]
  linarith [Real.pi_lt_d20]

theorem test2_of (H : Proof) {Y : Config} (hy : minimizes Y) {A : Faceted Y} (g : Geometry A) :
    A.Test2 := by
  intro i j R f p
  have E : energy Y ≤ Two.U := by unfold Two.U;linarith [Orbit.minimum_ceiling hy]
  exact sufficient.not_ge ((add_le_add le_rfl (patch_sum R H g p)).trans
    ((bill_upper R g).trans (add_le_add E le_rfl)))
end T31.Quad

-- The local theorem audit includes private lemmas.
