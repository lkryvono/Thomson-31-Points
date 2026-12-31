module
public import T31.JetShape

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane.Fix
open Cert T31.Face
noncomputable section

open Form
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
def component (s : ℝ) (P : ℝ) (m : Model) : Fees ℝ :=
  ⟨P + m.B.v s + m.C.v s, m.w.v s/2, m.a.v s,m.b.v s,m.z.v s⟩

theorem bit_mod (dr : ℕ) : dr.testBit 0 = decide (dr%2 ≠ 0) := by
  rw [Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one dr with e|e <;> simp [e]

def realBody (dr : ℕ) (s P B w m A : ℝ) (q : V) : Fees ℝ :=
  ⟨P + signD dr*B + billC A m q,w/2,
    if dr%2=0 then billU s m q else billV s m q,
    if dr%2=0 then billV s m q else billU s m q, signD dr * billZ s m q⟩

theorem body_eval (s P : ℝ) (dr : ℕ) (B w m A x y z : Jet) :
    component s P (body (dr.testBit 0) (flipJ (dr.testBit 0) B) w m A x y z) =
    realBody dr s P (B.v s) (w.v s) (m.v s) (A.v s) !₂[x.v s,y.v s,z.v s] := by
  have e : denJet.v s = (Real.sqrt (4-s^2))⁻¹ := by
    change (Real.sqrt (4+(-1)*(s*s)))⁻¹ = _
    rw [sq,neg_one_mul,sub_eq_add_neg]
  have z0 : riJet.v s = s⁻¹ := rfl
  rcases Nat.mod_two_eq_zero_or_one dr with a|a <;>
    simp [component,body,flipJ,bit_mod,a,realBody,signD,twiceJ,Jet.add,Jet.mul,Jet.scale,
      Jet.constant,billC,billU,billV,billZ,e,z0,div_eq_mul_inv] <;> constructor <;> ring_nf <;> simp

theorem model_eval {d : Data} {l : ℕ} {s t : ℝ} (k : knots d = true)
    (p : Piece d s l t) (dr : ℕ) :
    component s (mainP d (dr/2) s) (model d dr l) = fees d dr s := by
  have W := arc_eval k p (val_W d d.w (dr/2))
  have B := arc_eval k p (val_B d (dr/2))
  unfold model fees
  dsimp only
  cases linked d (dr/2)
  · rcases Nat.mod_two_eq_zero_or_one dr with a|a <;>
      simp [component,bare,flipJ,bit_mod,a,signD,W,B,Jet.constant,Jet.scale]
  simp only [cond_true,if_true]
  rw [body_eval,B,W,arc_eval k p (val_W d d.m (dr/2)),arc_eval k p (val_W d d.A _),
    arc_eval k p (val_T d _ 0),arc_eval k p (val_T d _ 1),arc_eval k p (val_T d _ 2)]
  rfl

end
end T31.One.Lane.Fix
