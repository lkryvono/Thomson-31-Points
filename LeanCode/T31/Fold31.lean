module
meta import T31Reader
public import T31.Settle13

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open T31 Speed
namespace Fold31
noncomputable section
loadShared "Fold31.bin"
noncomputable def signed (a i : ℕ) := (Speed.field a 48 i : ℤ)-4398046511104
open FP T31.Lanes
noncomputable def add : ℤ := -857493424
noncomputable def q := signed Fq
noncomputable def tags : Tags := ⟨6,field Fh 8,field Fl 8,
 fun i j k => signed Fc ((i*4+j)*4+k),
 fun i j k a => signed Fd (((i*4+j)*4+k)*4+a),
 fun i o j k => signed Fe (((i*6+o)*6+j)*6+k)⟩
noncomputable def scheme (p : Face.Price) (t : Face.P16.Tr) : Fold :=
 ⟨p,Axes.wage FWage,t,prices true FPrice,add,q⟩
noncomputable def sample := scheme ⟨0,fun _ => 0,0,0,0,0,0,0,0,0,0⟩ (fun _ _ => 0)
theorem wages : every (fun i => decide (10000000000*q i ≤ -2*FP.πup*Axes.wage FWage i)) 6 = true := by decide +kernel
noncomputable def inner (i j : ℕ) :=
 let v := List.range tags.m
 v.all fun k => v.all fun x =>
   decide (tags.E i x j k = -tags.E x i k j) && v.all fun y => v.all (tags.test sample i j k x y)
theorem c00 : inner 0 0 = true := by decide +kernel
theorem c01 : inner 0 1 = true := by decide +kernel
theorem c02 : inner 0 2 = true := by decide +kernel
theorem c03 : inner 0 3 = true := by decide +kernel
theorem c04 : inner 0 4 = true := by decide +kernel
theorem c05 : inner 0 5 = true := by decide +kernel
theorem c10 : inner 1 0 = true := by decide +kernel
theorem c11 : inner 1 1 = true := by decide +kernel
theorem c12 : inner 1 2 = true := by decide +kernel
theorem c13 : inner 1 3 = true := by decide +kernel
theorem c14 : inner 1 4 = true := by decide +kernel
theorem c15 : inner 1 5 = true := by decide +kernel
theorem c20 : inner 2 0 = true := by decide +kernel
theorem c21 : inner 2 1 = true := by decide +kernel
theorem c22 : inner 2 2 = true := by decide +kernel
theorem c23 : inner 2 3 = true := by decide +kernel
theorem c24 : inner 2 4 = true := by decide +kernel
theorem c25 : inner 2 5 = true := by decide +kernel
theorem c30 : inner 3 0 = true := by decide +kernel
theorem c31 : inner 3 1 = true := by decide +kernel
theorem c32 : inner 3 2 = true := by decide +kernel
theorem c33 : inner 3 3 = true := by decide +kernel
theorem c34 : inner 3 4 = true := by decide +kernel
theorem c35 : inner 3 5 = true := by decide +kernel
theorem c40 : inner 4 0 = true := by decide +kernel
theorem c41 : inner 4 1 = true := by decide +kernel
theorem c42 : inner 4 2 = true := by decide +kernel
theorem c43 : inner 4 3 = true := by decide +kernel
theorem c44 : inner 4 4 = true := by decide +kernel
theorem c45 : inner 4 5 = true := by decide +kernel
theorem c50 : inner 5 0 = true := by decide +kernel
theorem c51 : inner 5 1 = true := by decide +kernel
theorem c52 : inner 5 2 = true := by decide +kernel
theorem c53 : inner 5 3 = true := by decide +kernel
theorem c54 : inner 5 4 = true := by decide +kernel
theorem c55 : inner 5 5 = true := by decide +kernel
theorem checked (p : Face.Price) (t : Face.P16.Tr) : tags.check (scheme p t) = true := by
  have lab : (List.range tags.m).all (fun i => Nat.blt (tags.L i) 6) = true := by decide +kernel
  have o : (List.range tags.m).all (fun i => (List.range tags.m).all (inner i)) = true := by
    change (List.range 6).all (fun i => (List.range 6).all (inner i)) = true
    simp only [show List.range 6 = [0,1,2,3,4,5] by rfl,List.all_cons,List.all_nil,c00,c01,c02,c03,c04,c05,c10,c11,c12,c13,c14,c15,c20,c21,c22,c23,c24,c25,c30,c31,c32,c33,c34,c35,c40,c41,c42,c43,c44,c45,c50,c51,c52,c53,c54,c55,Bool.and_true]
  rw [List.all_eq_true] at lab o
  rw [Tags.check,List.all_eq_true]
  intro i hi
  exact Bool.and_eq_true _ _ |>.mpr ⟨lab i hi,o i hi⟩

end
end Fold31

-- The local theorem audit includes private lemmas.
