module
import all T31.BindInputs
import all T31.Certificates.Labeledge.Labeledge1
public import T31.BindInputs
public import T31.BindWindow

@[expose] public section
namespace T31.Labels.Bind
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem slices : every (part edge1Block X2BT) 36 = true := by decide +kernel
end T31.Labels.Bind

-- The local theorem audit includes private lemmas.
