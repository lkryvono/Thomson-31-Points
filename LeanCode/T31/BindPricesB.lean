module
import all T31.BindInputs
import all T31.Certificates.Labeledge.Labeledge1
public import T31.BindSlice
public import T31.BindWindow

@[expose] public section
namespace T31.Labels.Bind
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem b44 : every (part edge1Block X2BT) 44 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  exact slices
theorem b50 : every (part edge1Block X2BT) 50 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  exact b44
theorem b55 : every (part edge1Block X2BT) 55 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  exact b50
theorem b59 : every (part edge1Block X2BT) 59 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  exact b55
theorem b62 : every (part edge1Block X2BT) 62 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  exact b59
theorem b65 : every (part edge1Block X2BT) 65 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  exact b62
theorem b68 : every (part edge1Block X2BT) 68 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  exact b65
theorem b70 : every (part edge1Block X2BT) 70 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  exact b68
theorem b72 : every (part edge1Block X2BT) 72 = true := by
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel,?_⟩
  exact b70
theorem prices_B {p : T31.Face.Price} {t : Functions}
    (raw : TableOK ⟨edge1.base,Axes.wage X2BW,edge1.B,Lanes.prices false X2BT⟩ p t) :
    TableOK edge1 p t :=
  transfer (b:=edge1Block) rfl W_B (check_of_part b72) raw
end T31.Labels.Bind

-- The local theorem audit includes private lemmas.
