module
public import T31.Slopes5
public import T31.Spokes5

@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option Elab.async false
open G16.Production T31 T31.Axes T31.Rims RayLines5
namespace Clearing5
noncomputable section
def b : Radials := ⟨Harmonic5.tab,Spokes5.rad,Spokes5.registers,slopes,axis⟩
theorem paid : Paid b := ⟨Harmonic5.cert,Spokes5.accepted,done⟩
end
end Clearing5

-- The local theorem audit includes private lemmas.
