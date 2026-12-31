module
public import T31.PinMain

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane.Fix
open Cert T31.Face
noncomputable section

open Z
def pay24 (d : Data) (n i : ℕ) :=
  (chargeM d i (ends d n).1 (ends d n).2:ℝ)/scale
def basisJet (n : ℕ) : Jet := ⟨Z n 0,P1 n,P2 n⟩
theorem basis_at (n : ℕ) (s : ℝ) : (basisJet n).At s := ⟨Z' n 0 s,P1' n s⟩

def legJet (d : Data) (n : ℕ) : Jet :=
   ⟨fun s => ∑ i : T24, pay24 d n i * (basisJet (i.val+1)).v s,
    fun s => ∑ i : T24, pay24 d n i * (basisJet (i.val+1)).d s,
    fun s => ∑ i : T24, pay24 d n i * (basisJet (i.val+1)).dd s⟩

theorem leg_at (d : Data) (n : ℕ) (s : ℝ) : (legJet d n).At s := by
  rw [Jet.At];dsimp only [legJet];constructor
  · exact HasDerivAt.fun_sum fun (i : T24) _ => (basis_at (i.val+1) s).1.const_mul (pay24 d n i)
  exact HasDerivAt.fun_sum fun (i : T24) _ => (basis_at (i.val+1) s).2.const_mul (pay24 d n i)

def direct (d : Data) (n : ℕ) :=
  (Jet.scale (1/2) Jet.recip).add (Jet.scale (-1) (legJet d n))
theorem direct_val (d : Data) (n : ℕ) (s : ℝ) : (direct d n).v s = mainP d n s := by
  change 1/2*s⁻¹ + (-1)*(legJet d n).v s = s⁻¹/2 - (legJet d n).v s
  ring
theorem direct_at (d : Data) (n : ℕ) {s : ℝ} (p : 0<s) : (direct d n).At s :=
  ((Jet.recip_at p.ne').scale _).add ((leg_at d n s).scale _)

theorem direct_dd (d : Data) (n : ℕ) (s : ℝ) :
   (direct d n).dd s = 1/s^3 + ∑ i : T24, pay24 d n i * (-P2 (i.val+1) s) := by
  simp only [direct,Jet.add,Jet.scale,Jet.recip,legJet,basisJet,mul_neg,Finset.sum_neg_distrib]
  ring

def jetForm (d : Data) (dr l : ℕ) : Form.Fees Jet :=
  let f := model d dr l
  ⟨((direct d (dr/2)).add f.B).add f.C,Jet.scale (1/2) f.w,f.a,f.b,f.z⟩

theorem sample_eq {d : Data} {l : ℕ} {s t : ℝ} (k : knots d = true)
    (p : Piece d s l t) (dr : ℕ) :
    fees d dr s = Form.sample (jetForm d dr l) s := by
  rw [← model_eval k p]
  simp only [Form.sample,jetForm,component,Jet.add,Jet.scale,direct_val]
  rw [one_div,inv_mul_eq_div]

end
end T31.One.Lane.Fix
