module
public import T31.Box13
meta import T31Reader
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
readBook16 "Axis13H5.bin"
open G16 G16.Box G16.Speed
namespace Tiles5
@[expose] public noncomputable def axis : Grid := ⟨Common16Site5N,Common16Site5W,228⟩
end Tiles5
