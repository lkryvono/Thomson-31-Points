module
import all T31.Fold31
public import T31.Deliver16
public import T31.Chunk16
public import T31.CatalogueA

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
open T31
namespace G16.ProdA
def zone (i : ℕ) := if i<6 then 0 else if i<9 then 1 else 2
def nodes (_ _ : ℕ) : T31.Axes.Partition := .one
noncomputable def src := (CalA.source zone nodes).signed 5
noncomputable def validLine (u : ℕ) := T31.Axes.Segment.ok src book.f book.g.translate book.W (pool u).translate
theorem hw : book.W = FWage := by decide +kernel
theorem ht : book.T = FPrice := by decide +kernel
end G16.ProdA
