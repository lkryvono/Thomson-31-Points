module
public import T31.Box13
meta import T31Reader
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
readBook16 "Axis13H4.bin"
open G16 G16.Box G16.Speed
namespace Tiles4
@[expose] public noncomputable def axis : Grid := ⟨Common16Site4N,Common16Site4W,258⟩
end Tiles4
