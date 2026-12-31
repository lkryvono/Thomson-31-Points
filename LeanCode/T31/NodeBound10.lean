module
public import T31.NodeLeg10
@[expose] public section
namespace T31.Node
open T31.One Lane Lane.Fix Cert T31.Face Lane.Form Node10
noncomputable section
open Est
set_option maxHeartbeats 2900000
set_option maxRecDepth 8192

variable {d : Data} {x σ τ κ : ℝ} {k l n i I j tl hh : ℕ} {u : Uni} {p : Pol} {c : Knot}
    {us : ℕ → Uni} {ts : ℕ → ℕ} {vs : ℕ → Base} {v : Base} {t : Tables} {a rows : ℕ → ℕ}

/-- Universal one-axis samples. The Legendre values y are shared with the tail.
    t uses the full knot denominator even for the truncated last cell. -/
structure Samples10 (d : Data) (k : ℕ) (u : Uni) (y : Fin 24 → ℕ) (κ x t : ℝ) : Prop where
  piece : Piece d x k t
  axis : Axis u (1-t) t x κ
  basis : Basis u y x

theorem endpoint10A {z : ℝ} {y : Fin 24 → ℕ} (kn : knots d = true)
    (link : linked d n = false) (sz : Coeff (readK d n k))
    (ps : Shifts p σ τ) (pw : Weights d n p)
    (sample : Samples10 d k u y κ x z)
    (tail : tl = tailWord d n y) :
    ApproxBare10 (score10A u tl (readK d n k) p) p σ τ κ x (fees d (2*n) x) (fees d (2*n+1) x) := by
  obtain ⟨eq1,eq2⟩ := point_dirsA kn sample.piece link
  rw [eq1,eq2]
  exact fullA sz sample.axis ps (leg_upper pw sample.basis tail)

theorem axisBound10A {y : ℕ → Fin 24 → ℕ} {z : ℕ → ℝ}
    (sn : Sensor d t a) (kn : knots d = true) (top : topology d = true)
    (aud : every (B4.audit d t rows) 87 = true) (bd : n < 87)
    (sp : SpanOK d k l) (sj : j < 2^l) (eq : 8*I+i=k*2^l+j) (lt : i < 8)
    (enc : Inputs10A u tl (readK d n k) p (atN (rows (2*n)) 768 k) (eWord d k l) v us ts vs)
    (ok : Node10.side1A u tl hh (readK d n k) p (atN (rows (2*n)) 768 k) (eWord d k l) v = true)
    (link : linked d n = false) (sz : Coeff (readK d n k))
    (ps : Shifts p σ τ) (pw : Weights d n p)
    (lo : hh.testBit (576*i+575) = true ∧ Samples10 d k (us i) (y i) κ (axis d l I i).lo (z i) ∧
      ts i = tailWord d n (y i))
    (hi : hh.testBit (576*(i+1)+575) = true ∧ Samples10 d k (us (i+1)) (y (i+1)) κ (axis d l I i).hi (z (i+1)) ∧
      ts (i+1) = tailWord d n (y (i+1)))
    (hx : (axis d l I i).inside x) :
    ((lanes10 false false vs).part σ κ).Valid (fees d (2*n) x) i ((axis d l I i).frac x) x ∧
    ((lanes10 false true vs).part τ κ).Valid (fees d (2*n+1) x) i ((axis d l I i).frac x) x := by
  exact bothSides10A sn kn top aud bd sp sj eq lt link enc ok
    ⟨lo.1,lo.2.1.axis.active,endpoint10A kn link sz ps pw lo.2.1 lo.2.2⟩
    ⟨hi.1,hi.2.1.axis.active,endpoint10A kn link sz ps pw hi.2.1 hi.2.2⟩ hx

theorem endpoint10 {z : ℝ} {y : Fin 24 → ℕ} (kn : knots d = true)
    (link : linked d n = true) (sz : Coeff (readK d n k))
    (ps : Shifts p σ τ) (pw : Weights d n p)
    (sample : Samples10 d k u y κ x z) (r : Detail u (1-z) z x)
    (tail : tl = tailWord d n y) :
    Approx10 (score10 u tl (readK d n k) p) p σ τ κ x (fees d (2*n) x) (fees d (2*n+1) x) := by
  obtain ⟨eq1,eq2⟩ := point_dirs kn sample.piece link
  rw [eq1,eq2]
  exact full sz sample.axis r ps (leg_upper pw sample.basis tail)

theorem axisBound10 {y : ℕ → Fin 24 → ℕ} {z : ℕ → ℝ}
    (sn : Sensor d t a) (kn : knots d = true) (top : topology d = true)
    (aud : every (B4.audit d t rows) 87 = true) (bd : n < 87)
    (sp : SpanOK d k l) (sj : j < 2^l) (eq : 8*I+i=k*2^l+j) (lt : i < 8)
    (enc : Inputs10 u tl (readK d n k) p (atN (rows (2*n)) 768 k) (atN (rows (2*n+1)) 768 k) (eWord d k l) v us ts vs)
    (ok : Node10.side1 u tl hh (readK d n k) p (atN (rows (2*n)) 768 k) (atN (rows (2*n+1)) 768 k) (eWord d k l) v = true)
    (link : linked d n = true) (sz : Coeff (readK d n k))
    (ps : Shifts p σ τ) (pw : Weights d n p)
    (lo : hh.testBit (576*i+575) = true ∧ Samples10 d k (us i) (y i) κ (axis d l I i).lo (z i) ∧
      Detail (us i) (1-z i) (z i) (axis d l I i).lo ∧
      ts i = tailWord d n (y i))
    (hi : hh.testBit (576*(i+1)+575) = true ∧ Samples10 d k (us (i+1)) (y (i+1)) κ (axis d l I i).hi (z (i+1)) ∧
      Detail (us (i+1)) (1-z (i+1)) (z (i+1)) (axis d l I i).hi ∧
      ts (i+1) = tailWord d n (y (i+1)))
    (hx : (axis d l I i).inside x) :
    ((lanes10 true false vs).part σ κ).Valid (fees d (2*n) x) i ((axis d l I i).frac x) x ∧
    ((lanes10 true true vs).part τ κ).Valid (fees d (2*n+1) x) i ((axis d l I i).frac x) x := by
  exact bothSides10 sn kn top aud bd sp sj eq lt enc ok
    ⟨lo.1,lo.2.1.axis.active,endpoint10 kn link sz ps pw lo.2.1 lo.2.2.1 lo.2.2.2⟩
    ⟨hi.1,hi.2.1.axis.active,endpoint10 kn link sz ps pw hi.2.1 hi.2.2.1 hi.2.2.2⟩ hx

end
end T31.Node
