module
public import T31.CertC
public import T31.PoolC

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
open T31
namespace G16.ProdC
noncomputable def validAny (u : ℕ) := T31.Axes.Segment.ok src whole.f whole.g.translate whole.W (extended u).translate
theorem former : T31.Trial.All validAny 0 1905 := by
  apply T31.Lanes.ofAll
  intro i hi
  change validAny (0+i) = true
  rw [Nat.zero_add]
  have ok := certified.2.1
  unfold G16.Trial.Program.rails at ok
  have v := T31.Trial.All.get ok i (Nat.zero_le _) hi
  unfold validAny extended
  rw [show Nat.blt i 1905 = true from Nat.blt_eq.mpr hi]
  exact v
end G16.ProdC
