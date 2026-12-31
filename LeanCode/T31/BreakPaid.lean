module
public import T31.BreakEnds

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane.Fix
open Cert T31.Face
noncomputable section

open Set Filter Form Block
open scoped Topology
set_option maxRecDepth 8192
variable {d : Data} {t : Tables} {m i k j l h p g : ℕ} {u v : ℝ} {ep : EP} {f : Row}
    {b c : Fees ℝ}

def factor (L H : ℝ) := scale*(H-L)^2/2

def SpanCost (d : Data) (t : Tables) (m l h : ℕ) (u v : ℝ) (b c : Fees ℝ)
    (i j k p : ℕ) :=
  ∀ n, l/128≤n → n≤(h-1)/128 → ∀ r, InStrip t d l h n r →
   factor (meshVal t l) (meshVal t h) * charge (jetForm d m n) b c i j k r u v ≤ max 0 (curveR p)

theorem Region.paid (w : Region d t l h) (hk : knots d = true)
    (T : ∀ s ∈ Icc (meshVal t l) (meshVal t h), Triangle s u v)
    (P : SpanCost d t m l h u v b c i j k p)
    (J : BreakCost d m u v (meshVal t l) (meshVal t h) f ep g) :
    PBound (billLine (fees d m) b c i j k u v) (meshVal t l) (meshVal t h) p
      (jumpsN f ep g (d.k-1)) := by
  intro lh
  let L := meshVal t l
  let H := meshVal t h
  have pos : 0<factor L H := div_pos (mul_pos scale_pos (pow_pos (sub_pos.mpr lh) _)) (by norm_num)
  let C := max 0 (curveR p) / factor L H
  have data : LocalData (fees d m) b c i j k u v L H C (times d L H) (penaltyJ d m u v L H) := by
    refine ⟨lh,fun _ e => w.cont hk lh T b c i j k e,fun x ex => T _ (Ioo_subset_Icc_self (mix_interior lh ex)),
      fun _ e => inner_of e,fun _ e => rate_pos e hk lh,?_,fun _ e => jump_of hk lh T e⟩
    intro x ex e
    obtain ⟨n,y,z,R,D⟩ := no_break w hk lh ex e
    have H0 := T _ R.1
    exact ⟨_,(le_div_iff₀' pos).mpr (P n y z _ R),no_break_near hk (z.trans_lt w.last) H0.stop D⟩
  apply data.paid _ (J.sum hk lh)
  rw [mul_div_right_comm,← factor,show C = max 0 (curveR p) / factor L H by rfl,
    mul_div_cancel₀ _ pos.ne']
  all_goals exact le_rfl

end
end T31.One.Lane.Fix
