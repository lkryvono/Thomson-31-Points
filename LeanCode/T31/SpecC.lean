module
import all T31.BindInputs
public import T31.Deliver16
public import T31.Chunk16
public import T31.CatalogueC

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
open T31
namespace G16.ProdC
def zone (i : ℕ) := if i<6 then 0 else if i<9 then 1 else 2
def nodes (_ _ : ℕ) : T31.Axes.Partition := .one
noncomputable def src := (CalC.source zone nodes).signed 4
noncomputable def validLine (u : ℕ) := T31.Axes.Segment.ok src book.f book.g.translate book.W (pool u).translate
theorem hw : book.W = X2CW := by decide +kernel
theorem ht : book.T = X2CT := by decide +kernel
end G16.ProdC
