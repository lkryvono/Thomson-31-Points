module
public import T31.Slopes4
public import T31.Spokes4

@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false
open G16.Production T31 T31.Axes T31.Rims RayLines4
namespace Clearing4
noncomputable section
def b : Radials := ⟨Harmonic4.tab,Spokes4.rad,Spokes4.registers,slopes,axis⟩
theorem paid : Paid b := ⟨Harmonic4.cert,Spokes4.accepted,done⟩
end
end Clearing4

-- The local theorem audit includes private lemmas.
