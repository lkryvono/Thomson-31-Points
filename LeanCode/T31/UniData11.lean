module
public import T31.Certificates.Rows.Rows11
public meta import T31.LoadU10
@[expose] public section
noncomputable section
namespace Node10
loadUni10 "UniData11.bin"
end Node10
open Cert
namespace T31.Node.Red
open Node10
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def stub : Data := ⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,23,856737407976464683958083741169802769259276775393674005842125143056764869852027506638715048815462335403596545896801483220793940592541710337804982728399549547576441264483352272363368069038443705278232692175521031021386570219977895751472821592793654542860725369855625185980000000,0,0,0,0,0⟩
theorem linkBook11 {l I Y : ℕ} {ps : List Piece10} {A B : TreeU}
    (p : page stub l I Y ps = true)
    (a : book stub A (l+1) (2*I) = true) (b : book stub B (l+1) (2*I+1) = true) :
    book stub (.node Y ps A B) l I = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨p,a⟩,b⟩
end T31.Node.Red
end
