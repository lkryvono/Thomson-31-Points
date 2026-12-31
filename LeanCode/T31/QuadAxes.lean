module
public import T31.QuadData

@[expose] public section
namespace T31.Quad
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem axis0 : valid qp.H band0.x band0.axis = true := by decide +kernel
theorem axis1 : valid qp.H band1.x band1.axis = true := by decide +kernel
theorem axis2 : valid qp.H band2.x band2.axis = true := by decide +kernel
theorem axis3 : valid qp.H band3.x band3.axis = true := by decide +kernel
theorem axis4 : valid qp.H band4.x band4.axis = true := by decide +kernel
theorem axis5 : valid qp.H band5.x band5.axis = true := by decide +kernel
theorem axis6 : valid qp.H band6.x band6.axis = true := by decide +kernel
theorem axis7 : valid qp.H band7.x band7.axis = true := by decide +kernel
theorem axis8 : valid qp.H band8.x band8.axis = true := by decide +kernel

end T31.Quad

-- The local theorem audit includes private lemmas.
