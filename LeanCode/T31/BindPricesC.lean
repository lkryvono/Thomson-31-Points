module
import all T31.BindInputs
import all T31.Certificates.LabelnearA.LabelnearA
public import T31.BindInputs
public import T31.BindWindow

@[expose] public section
namespace T31.Labels.Bind
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem c36 : every (part nearABlock X2CT) 36 = true := by decide +kernel
theorem c44 : every (part nearABlock X2CT) 44 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  exact c36
theorem c50 : every (part nearABlock X2CT) 50 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  exact c44
theorem c55 : every (part nearABlock X2CT) 55 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  exact c50
theorem c59 : every (part nearABlock X2CT) 59 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  exact c55
theorem c62 : every (part nearABlock X2CT) 62 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  exact c59
theorem c65 : every (part nearABlock X2CT) 65 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  exact c62
theorem c68 : every (part nearABlock X2CT) 68 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  exact c65
theorem c70 : every (part nearABlock X2CT) 70 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  exact c68
theorem c72 : every (part nearABlock X2CT) 72 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  exact c70
theorem prices_C {p : T31.Face.Price} {t : Functions}
    (raw : TableOK ⟨nearA.base,Axes.wage X2CW,nearA.B,Lanes.prices false X2CT⟩ p t) :
    TableOK nearA p t :=
  transfer (b:=nearABlock) rfl W_C (check_of_part c72) raw
end T31.Labels.Bind

-- The local theorem audit includes private lemmas.
