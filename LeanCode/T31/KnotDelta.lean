module
public import T31.BreakRat

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane.Fix
open Cert T31.Face
noncomputable section

open Set Form Block
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000
structure ValuesK (α : Type) where
  (offset half a b z : α)
def difference (a b : Fees Jet) (s : ℝ) : ValuesK ℝ :=
  ⟨b.offset.d s-a.offset.d s, 2*(a.halfW.d s-b.halfW.d s),
   b.u.d s-a.u.d s,b.v.d s-a.v.d s,b.z.d s-a.z.d s⟩
structure ParamsK (α : Type) where
  (offset half gain x y : α)

def params {α : Type} [Field α] (B w A m x y z dm dx dy dz F : α) : ParamsK α :=
  let c := 4 + (x*x+y*y+z*z)
  let dc := dx*x+x*dx+(dy*y+y*dy)+(dz*z+z*dz)
  ⟨B+1/2*(A+(-1)*(dm*c+m*dc)),-w,2*(dm*x+m*dx),F*(2*(dm*y+m*dy)),F*(2*(2*(dm*z+m*dz)))⟩

def knParams (d : Data) (n k : ℕ) :=
  let e := n/2
  let m := rawW d d.m e
  let v := rawT d e
  let V := fun (f : ℕ → ℕ) => qv (f (k+1))
  let J := deltaQ d k
  let F := sgnQ (n.testBit 0)
  let B := F*J (rawB d e)
  let w := J (rawW d d.w e)
  bif linked d e then params B w (J (rawW d d.A (opp d e))) (V m)
    (V (v 0)) (V (v 1)) (V (v 2))
    (J m) (J (v 0)) (J (v 1)) (J (v 2)) F
  else (⟨B,-w,0,0,0⟩ : ParamsK ℚ)
def resultK (q : ParamsK ℚ) (s : ℝ) : ValuesK ℝ :=
  ⟨q.offset,q.half,(q.gain:ℝ)*denJet.v s+(-1)*((q.x:ℝ)*riJet.v s),
   (q.gain:ℝ)*denJet.v s+(q.x:ℝ)*riJet.v s, (q.y:ℝ)*riJet.v s*denJet.v s⟩

def formK (P : Jet) (M : Model) : Fees Jet :=
  ⟨(P.add M.B).add M.C,Jet.scale (1/2) M.w,M.a,M.b,M.z⟩
variable {B B' w w' m m' A A' x x' y y' z z' : Jet} {s : ℝ}
    {vB vw vm vA vx vy vz dB dw dm dA dx dy dz : ℚ}

theorem diff_body (P : Jet) (b : Bool)
    (hB : KJ B B' s (↑vB) (↑dB)) (hw : KJ w w' s (↑vw) (↑dw))
    (hA : KJ A A' s (↑vA) (↑dA)) (hm : KJ m m' s (↑vm) (↑dm))
    (hx : KJ x x' s (↑vx) (↑dx)) (hy : KJ y y' s (↑vy) (↑dy)) (hz : KJ z z' s (↑vz) (↑dz)) :
    difference (formK P (body b (flipJ b B) w m A x y z))
      (formK P (body b (flipJ b B') w' m' A' x' y' z')) s =
    resultK (params (sgnQ b*dB) dw dA vm vx vy vz dm dx dy dz (sgnQ b)) s := by
  have K := (KJ.same (Jet.constant 4) s).sum (((hx.prod hx).sum (hy.prod hy)).sum (hz.prod hz))
  have C := (hA.sum ((hm.prod K).mul (-1))).mul (1/2)
  have f1 := ((KJ.same P s).sum (hB.flip b)).sum C
  have f2 := hw.mul (1/2)
  have a0 := (hm.prod hx).twice.prod (KJ.same denJet s)
  have a1 := ((hm.prod hy).twice.flip b).prod (KJ.same riJet s)
  have z0 := (((hm.prod hz).twice.twice.flip b).prod (KJ.same riJet s)).prod (KJ.same denJet s)
  have f3 := a0.sum (a1.mul (-1))
  have f4 := a0.sum a1
  simp only [difference,formK,body,resultK,params,f1.d,f3.d,f4.d,z0.d]
  have F : 2*((Jet.scale (1/2) w).d s-(Jet.scale (1/2) w').d s) = -(dw:ℝ) := by
    linarith only [f2.d]
  rw [F]
  simp only [Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_neg,Rat.cast_one,Rat.cast_ofNat,
    Jet.constant,zero_add,mul_zero,add_zero]

end
end T31.One.Lane.Fix
