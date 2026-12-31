module
public import T31.JetCost
public import T31.JetGuard
public import T31.Pins4

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane.Fix
open Cert T31.Face
noncomputable section

open Form
variable {d : Data} {s : ℝ} {a : Exp} {f : Model}

theorem NodeCheck.pin {p r h : ℕ} (u : NodeCheck a p r h) (g : GoodJet a f s)
    {P : ℝ} (low : measuredP r - val h ≤ P) (x y : ℝ) :
    PinNode p (spot (component s P f) s x y) := by
  have e : (spot (component s P f) s x y).halfW = f.w.v s := by
    change 2*(f.w.v s/2) = _
    ring
  refine ⟨?_,?_,?_,u.u.trans g.a0.x.lo,u.v.trans g.b0.x.lo,u.z.trans g.z0.x.lo⟩
  · exact u.offset.trans (add_le_add (add_le_add low g.B.x.lo) g.C.x.lo)
  · rw [e];exact u.low.trans g.w.x.lo
  rw [e];exact g.w.x.hi.trans u.high

def Controls (g : ℕ) :=
   let r := measuredP (at40 g 0)
   Balanced g ∧ measuredP (at40 g 1) ≤ r⁻¹/2 ∧
    ∀ i, i<24 → Zonal.P (i+1) (Jet.dot.v r) ≤ channel104 g i

theorem node_pin {dr l g p : ℕ} (hk : knots d = true) (ht : topology d = true)
    (b : dr<174) (ell : l+1<d.k) (a : Controls g)
    (w : Slab (at40 d.kn l) (at40 d.kn (l+1)) (at40 g 0) (at40 g 0) s)
    (t : DenData (g >>> 80) s) (e : node d dr (coeff d dr) l g p = true)
    (x y : ℝ) : PinNode p (spot (fees d dr s) s x y) := by
  have h := le_antisymm w.atS.2 w.atS.1
  have low : knot d l ≤ s := le_trans
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr w.lo) scale_pos.le) w.atS.1
  have high : s ≤ knot d (l+1) := le_trans w.atS.2
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr w.hi) scale_pos.le)
  obtain ⟨u,hu,eu⟩ := mix_exists low high
  have piece : Piece d s l u := ⟨ell,hu,eu.symm⟩
  rw [← model_eval hk piece]
  apply (decode_node e).pin (getE_good d dr l _ _ _ w t)
  rw [mainP,h]
  exact sub_le_sub a.2.1 (harmonic_upper ht b a.1 _ a.2.2)

end
end T31.One.Lane.Fix
