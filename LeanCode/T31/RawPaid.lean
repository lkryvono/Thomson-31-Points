module
public import T31.RawOwn
public import T31.RawSides

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane.Fix
open Cert T31.Face
noncomputable section

open Set Form Block
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
variable {r u v F L H : ℝ} {a b c : Fees ℝ} {k n p z w y x j l m i : ℕ} {d : Data} {f g h : Row}
theorem Envelope.pay (P : Envelope f r u v F) (T : Triangle r u v)
    (hu : 0 ≤ Jet.dot.v u) (hv : 0 ≤ Jet.dot.v v) (pos : 0 ≤ F)
    (A : Fixed (fees d n r) r z) (B : Fixed b u w) (C : Fixed c v y)
    (eq : fees d n r = sample (jetForm d n k) r)
    (cap : Caps d n k (atN p 768 0) r) (E : Lines6 z (atN p 768 0))
    (x1 x2 : ℕ) :
    F*charge (jetForm d n k) b c i j l r u v ≤
      curveR (Block.axisN f m i j l (singleWG f h g p z) (singleWG g f h x1 w) (singleWG h g f x2 y)) := by
  have K := (((P.own T hu hv pos cap E).add (P.cross T B C)).add (P.angle T m i j l)).add (P.d2 pos A B C eq)
  unfold charge
  rw [mul_add,mul_add,mul_add]
  have V (t : ℕ) : feeR t (2+2+1+5) = curveR t := by unfold feeR curveR;norm_num
  unfold AtFee at K
  rw [V] at K
  exact K

theorem blowup {r F : ℝ} (a : 0≤r) (g : r≤F) (w : F*L≤H) : r*L≤max 0 H := by
  rcases le_total L 0 with e|e
  · exact (mul_nonpos_of_nonneg_of_nonpos a e).trans (le_max_left ..)
  exact ((mul_le_mul_of_nonneg_right g e).trans w).trans (le_max_right ..)

theorem Projected.pay {t : Tables} {m0 m1 m2 l1 l2 h1 h2 x1 x2 : ℕ}
    (hk : knots d = true) {s : ℕ → ℕ} (sn : Sensor d t s)
    (a : Projected d t m0 n k p z) (b : Projected d t m1 l1 h1 x1 w)
    (c : Projected d t m2 l2 h2 x2 y)
    (U : u ∈ Icc (meshVal t l1) (meshVal t h1)) (V : v ∈ Icc (meshVal t l2) (meshVal t h2))
    (G : ∀ r ∈ Icc (meshVal t n) (meshVal t k), Abacus f (meshVal t n) (meshVal t k) r u v) :
    SpanCost d t m0 n k u v (fees d m1 u) (fees d m2 v) i j l
      (Block.axisN f m i j l (singleWG f h g p z) (singleWG g f h x1 w) (singleWG h g f x2 y)) := by
  intro o x0 y0 r e
  obtain ⟨T,F,g0,⟨P⟩⟩ := G r e.1
  have g1 : 0≤factor (meshVal t n) (meshVal t k) := div_nonneg (mul_nonneg scale_pos.le (sq_nonneg _)) (by norm_num)
  obtain ⟨_,K⟩ := piece_mem hk (y0.trans_lt a.region.last) e.2
  obtain ⟨s1,_,r1,E1⟩ := b.region.locate hk U
  obtain ⟨s2,_,r2,E2⟩ := c.region.locate hk V
  have y1 := pos_dot _ (sn.inside (spanK hk (r1.trans_lt b.region.last)) E1.2)
  have y2 := pos_dot _ (sn.inside (spanK hk (r2.trans_lt c.region.last)) E2.2)
  exact blowup g1 g0 (P.pay T y1 y2 (g1.trans g0) (a.fixed r e.1) (b.fixed u U) (c.fixed v V)
    (sample_eq hk K _) (a.smooth _ x0 y0 r e) a.lines x1 x2)

end
end T31.One.Lane.Fix
