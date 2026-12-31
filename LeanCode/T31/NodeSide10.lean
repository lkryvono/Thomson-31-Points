module
public import T31.NodeReady10
@[expose] public section
namespace T31.Node
open T31.One Lane Lane.Fix Cert T31.Face Lane.Form Node10
noncomputable section
set_option maxHeartbeats 2900000
set_option maxRecDepth 8192

variable {d : Data} {x σ τ κ : ℝ} {k l n i I j tl hh : ℕ} {u : Uni} {p : Pol} {c : Knot}
    {us : ℕ → Uni} {ts : ℕ → ℕ} {vs : ℕ → Base} {v : Base} {t : Tables} {a rows : ℕ → ℕ}

theorem bothSides10
    (sn : Sensor d t a) (kn : knots d = true) (top : topology d = true)
    (aud : every (B4.audit d t rows) 87 = true) (bd : n < 87)
    (sp : SpanOK d k l) (sj : j < 2^l) (eq : 8*I+i=k*2^l+j) (lt : i < 8)
    (enc : Inputs10 u tl c p (atN (rows (2*n)) 768 k) (atN (rows (2*n+1)) 768 k) (eWord d k l) v us ts vs)
    (ok : Node10.side1 u tl hh c p (atN (rows (2*n)) 768 k) (atN (rows (2*n+1)) 768 k) (eWord d k l) v = true)
    (lo : hh.testBit (576*i+575) = true ∧ (us i).on = 1 ∧
      Approx10 (score10 (us i) (ts i) c p) p σ τ κ (axis d l I i).lo
        (fees d (2*n) (axis d l I i).lo) (fees d (2*n+1) (axis d l I i).lo))
    (hi : hh.testBit (576*(i+1)+575) = true ∧ (us (i+1)).on = 1 ∧
      Approx10 (score10 (us (i+1)) (ts (i+1)) c p) p σ τ κ (axis d l I i).hi
        (fees d (2*n) (axis d l I i).hi) (fees d (2*n+1) (axis d l I i).hi))
    (hx : (axis d l I i).inside x) :
    ((lanes10 true false vs).part σ κ).Valid (fees d (2*n) x) i ((axis d l I i).frac x) x ∧
    ((lanes10 true true vs).part τ κ).Valid (fees d (2*n+1) x) i ((axis d l I i).frac x) x := by
  have op := audit_opp10 aud bd sp.start
  have L := ready10 (v:=vs) (i:=i) lo.2.1 op
    (unpack10 enc ok i lo.1 (by omega)) lo.2.2
  have H := ready10 (v:=vs) (i:=i+1) hi.2.1 op
    (unpack10 enc ok (i+1) hi.1 (by omega)) hi.2.2
  obtain ⟨sl,size⟩ := span_cell sp sj eq
  have c1 := side_curved10 kn sl (fun _ z =>
    caps9 sn kn top aud (show 2*n<174 by omega) sl z) σ κ
  have c2 := side_curved10 kn sl (fun _ z =>
    caps9 sn kn top aud (show 2*n+1<174 by omega) sl z) τ κ
  exact ⟨interpolate10 sp.deep sl size c1 L.1 H.1 hx,
    interpolate10 sp.deep sl size c2 L.2 H.2 hx⟩

theorem bothSides10A
    (sn : Sensor d t a) (kn : knots d = true) (top : topology d = true)
    (aud : every (B4.audit d t rows) 87 = true) (bd : n < 87)
    (sp : SpanOK d k l) (sj : j < 2^l) (eq : 8*I+i=k*2^l+j) (lt : i < 8)
    (bare : linked d n = false)
    (enc : Inputs10A u tl c p (atN (rows (2*n)) 768 k) (eWord d k l) v us ts vs)
    (ok : Node10.side1A u tl hh c p (atN (rows (2*n)) 768 k) (eWord d k l) v = true)
    (lo : hh.testBit (576*i+575) = true ∧ (us i).on = 1 ∧
      ApproxBare10 (score10A (us i) (ts i) c p) p σ τ κ (axis d l I i).lo
        (fees d (2*n) (axis d l I i).lo) (fees d (2*n+1) (axis d l I i).lo))
    (hi : hh.testBit (576*(i+1)+575) = true ∧ (us (i+1)).on = 1 ∧
      ApproxBare10 (score10A (us (i+1)) (ts (i+1)) c p) p σ τ κ (axis d l I i).hi
        (fees d (2*n) (axis d l I i).hi) (fees d (2*n+1) (axis d l I i).hi))
    (hx : (axis d l I i).inside x) :
    ((lanes10 false false vs).part σ κ).Valid (fees d (2*n) x) i ((axis d l I i).frac x) x ∧
    ((lanes10 false true vs).part τ κ).Valid (fees d (2*n+1) x) i ((axis d l I i).frac x) x := by
  have op := audit_opp10 aud bd sp.start
  have L := ready10A (v:=vs) (i:=i) lo.2.1 op
    (unpack10A enc ok i lo.1 (by omega)) lo.2.2
  have H := ready10A (v:=vs) (i:=i+1) hi.2.1 op
    (unpack10A enc ok (i+1) hi.1 (by omega)) hi.2.2
  obtain ⟨sl,size⟩ := span_cell sp sj eq
  have c1 := side_curved10 kn sl (fun _ z =>
    caps9 sn kn top aud (show 2*n<174 by omega) sl z) σ κ
  have b1 : linked d ((2*n)/2) = false := by rw [show (2*n)/2 = n by omega];exact bare
  have c2 := side_curved10 kn sl (fun _ z =>
    caps9 sn kn top aud (show 2*n+1<174 by omega) sl z) τ κ
  have b2 : linked d ((2*n+1)/2) = false := by rw [show (2*n+1)/2 = n by omega];exact bare
  exact ⟨interpolateBare10 sp.deep b1 sl size c1 L.1 H.1 hx,
    interpolateBare10 sp.deep b2 sl size c2 L.2 H.2 hx⟩
end
end T31.Node
