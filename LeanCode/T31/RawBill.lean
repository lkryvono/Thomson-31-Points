module
public import T31.RawJump

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane.Fix
open Cert T31.Face
noncomputable section

open Set Form Block
set_option maxRecDepth 8192
variable {r u v F L H : ℝ} {a b c : Fees ℝ} {k n p z w y x j l m i : ℕ} {d : Data} {f g h : Row}
    {t : Tables} {ep : EP}

def Geom (d : Data) (f : Row) (L H r u v : ℝ) :=
  Abacus f L H r u v ∧ ∀ i ∈ interior d L H, r=knot d (i+1) →
    Kink f (41+12*i) r u v (tax L H r)
def spikeN (d : Data) (ep : EP) (i j : ℕ) := atN ep.js 336 (i*(d.k-1)+j+1)
def Spiked (d : Data) (ep : EP) (m i : ℕ) :=
  ∀ j, j+1<d.k-1 → Jumps (jetForm d m j) (jetForm d m (j+1)) (knot d (j+1)) (spikeN d ep i j)
theorem Spiked.bill (J : Spiked d ep m i) (lh : L<H)
    (hu : 0≤Jet.dot.v u) (hv : 0≤Jet.dot.v v)
    (G : ∀ r ∈ Icc L H, Geom d f L H r u v) : BreakCost d m u v L H f ep i := by
  intro j hj
  obtain ⟨e,h⟩ := int_iff.mp hj
  have P := (G _ (Ioo_subset_Icc_self h)).2 _ hj rfl
  have t : 0≤tax L H (knot d (j+1)) :=
    div_nonneg (mul_nonneg (mul_nonneg scale_pos.le (sub_nonneg.mpr h.1.le)) (sub_nonneg.mpr h.2.le))
      (sub_nonneg.mpr lh.le)
  exact P.jump t hu hv (J j e)

theorem Projected.dot {s : ℕ → ℕ} (a : Projected d t m n k p z) (hk : knots d = true)
    (sn : Sensor d t s) (U : u ∈ Icc (meshVal t n) (meshVal t k)) : 0≤Jet.dot.v u := by
  obtain ⟨_,_,r,E⟩ := a.region.locate hk U
  exact pos_dot _ (sn.inside (spanK hk (r.trans_lt a.region.last)) E.2)

theorem Projected.bound {m0 m1 m2 l1 l2 h1 h2 x1 x2 : ℕ}
    (hk : knots d = true) {s : ℕ → ℕ} (sn : Sensor d t s)
    (a : Projected d t m0 n k p z) (b : Projected d t m1 l1 h1 x1 w)
    (c : Projected d t m2 l2 h2 x2 y)
    (U : u ∈ Icc (meshVal t l1) (meshVal t h1)) (V : v ∈ Icc (meshVal t l2) (meshVal t h2))
    (G : ∀ r ∈ Icc (meshVal t n) (meshVal t k), Geom d f (meshVal t n) (meshVal t k) r u v)
    (J : Spiked d ep m0 x) :
    PBound (billLine (fees d m0) (fees d m1 u) (fees d m2 v) i j l u v)
      (meshVal t n) (meshVal t k)
      (Block.axisN f m i j l (singleWG f h g p z) (singleWG g f h x1 w) (singleWG h g f x2 y))
      (jumpsN f ep x (d.k-1)) := by
  intro z0
  exact a.region.paid hk (fun r hr => (G r hr).1.1)
    (a.pay hk sn b c U V (fun r hr => (G r hr).1))
    (J.bill z0 (b.dot hk sn U) (c.dot hk sn V) G) z0

end
end T31.One.Lane.Fix
