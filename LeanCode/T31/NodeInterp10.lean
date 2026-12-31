module
public import T31.NodeFee10
@[expose] public section
namespace T31.Node
open T31.One Lane Lane.Fix Cert T31.Face Lane.Form
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192

structure BasePart10 where
  (sc U V Z wu wr : Vector10)
  (σ κ : ℝ)

/-- The two endpoint tests for one oriented side are applied on the closed slab. -/
structure BasePart10.AtNode (s : BasePart10) (a : Fees ℝ) (row e i : ℕ) (x : ℝ) : Prop where
  S : s.sc i + fs10 row e ≤ a.offset + 2*a.halfW - s.σ + 2
  U : s.U i + fu10 row 2 e ≤ a.u + 2
  V : s.V i + fu10 row 3 e ≤ a.v + 2
  Z : s.Z i + fu10 row 4 e ≤ a.z + 1
  W : 2*a.halfW ≤ s.wu i
  R : s.wr i + fw10 row e ≤ 2*a.halfW*(x^2-s.κ) + 1/16

structure BasePart10.Valid (s : BasePart10) (a : Fees ℝ) (i : ℕ) (p x : ℝ) : Prop where
  S : mean1 p s.sc i ≤ a.offset + 2*a.halfW - s.σ + 2
  U : mean1 p s.U i ≤ a.u + 2
  V : mean1 p s.V i ≤ a.v + 2
  Z : mean1 p s.Z i ≤ a.z + 1
  W : 2*a.halfW ≤ mean1 p s.wu i
  R : mean1 p s.wr i ≤ 2*a.halfW*(x^2-s.κ) + 1/16

variable {X : Segment} {x a b C F : ℝ} {f : ℝ → ℝ}

theorem paid_lerp10 (v : X.Valid) (hx : X.inside x) (h : Upper X f C)
    (hF : 0 ≤ F) (bound : X.fee C ≤ F)
    (lo : a + F ≤ f X.lo) (hi : b + F ≤ f X.hi) :
    lerp (X.frac x) a b ≤ f x := by
  have p := lerp_mono (pos_mem v.2.1 hx) lo hi
  rw [show lerp (T31.Face.pos X.lo X.hi x) (a+F) (b+F) = lerp (X.frac x) a b + F by
    unfold Segment.frac lerp;ring] at p
  have q : C*bump X.lo X.hi x ≤ F := by
    rcases le_total C 0 with c|c
    · exact (mul_nonpos_of_nonpos_of_nonneg c (bump_nonneg hx)).trans hF
    apply le_trans (mul_le_mul_of_nonneg_left (bump_le _ _ _) c)
    rwa [← mul_div_assoc]
  have z : lerp (X.frac x) (f X.lo) (f X.hi) - C*bump X.lo X.hi x ≤ f x :=
    h.curved v x hx
  unfold Segment.frac at *
  linarith only [p,q,z]

variable {d : Data} {dr k l w : ℕ}

def sideS (σ : ℝ) (a : Fees ℝ) := a.offset + 2*a.halfW - σ + 2
def sideR (κ : ℝ) (a : Fees ℝ) (r : ℝ) := 2*a.halfW*(r^2-κ) + 1/16

structure SideCurved10 (X : Segment) (d : Data) (dr w : ℕ) (σ κ : ℝ) : Prop where
  S : Upper X (fun x => sideS σ (fees d dr x)) (lc w 1 + lc w 5)
  U : Upper X (fun x => (fees d dr x).u + 2) (lc w 2)
  V : Upper X (fun x => (fees d dr x).v + 2) (lc w 3)
  Z : Upper X (fun x => (fees d dr x).z + 1) (lc w 4)
  W : Upper X (fun x => -(2*(fees d dr x).halfW)) 0
  R : Upper X (fun x => sideR κ (fees d dr x) x) (2*lc w 0)

theorem side_curved10 (kn : knots d = true) (sl : Slab d k X)
    (caps : ∀ r, X.inside r → Caps d dr k w r) (σ κ : ℝ) :
    SideCurved10 X d dr w σ κ := by
  let m := model d dr k
  let j := direct d (dr/2)
  have stab (r : ℝ) (p : X.inside r) : j.At r ∧ Stable m r := by
    obtain ⟨a,b,c⟩ := sl.valid
    obtain ⟨u,v⟩ := p
    have r0 : 0 < r := by linarith
    exact ⟨direct_at d _ r0,model_stable d _ _ r0 (by linarith)⟩
  constructor
  · refine ⟨(((j.add m.B).add m.C).add m.w).add (Jet.constant (2-σ)),?_⟩
    intro r p
    obtain ⟨a,b⟩ := stab r p
    refine ⟨?_,(((a.add b.B).add b.C).add b.w).add (Jet.constant_at _ _),?_⟩
    · simp only [sl.interp (dr:=dr) kn p]
      change j.v r + m.B.v r + m.C.v r + m.w.v r + (2-σ) =
        j.v r + m.B.v r + m.C.v r + 2*(1/2*m.w.v r)-σ+2
      ring
    change j.dd r + m.B.dd r + m.C.dd r + m.w.dd r + 0 ≤ _
    have z : m.B.dd r = 0 ∧ m.w.dd r = 0 := linear_dd d dr k r
    rw [z.1,z.2,add_zero,add_zero,add_zero,add_comm]
    exact add_le_add (caps r p).C (caps r p).R
  · refine ⟨m.a.add (Jet.constant 2),?_⟩
    intro r p
    refine ⟨?_,(stab _ p).2.a0.add (Jet.constant_at _ _),?_⟩
    · simp only [sl.interp (dr:=dr) kn p] <;> rfl
    change m.a.dd r + 0 ≤ _
    rw [add_zero]
    exact (caps r p).A
  · refine ⟨m.b.add (Jet.constant 2),?_⟩
    intro r p
    refine ⟨?_,(stab _ p).2.b0.add (Jet.constant_at _ _),?_⟩
    · simp only [sl.interp (dr:=dr) kn p] <;> rfl
    change m.b.dd r + 0 ≤ _
    rw [add_zero]
    exact (caps r p).B
  · refine ⟨m.z.add (Jet.constant 1),?_⟩
    intro r p
    refine ⟨?_,(stab _ p).2.z0.add (Jet.constant_at _ _),?_⟩
    · simp only [sl.interp (dr:=dr) kn p] <;> rfl
    change m.z.dd r + 0 ≤ _
    rw [add_zero]
    exact (caps r p).Z
  · refine ⟨Jet.scale (-1) m.w,?_⟩
    intro r p
    refine ⟨?_,(stab _ p).2.w.scale _,?_⟩
    · simp only [sl.interp (dr:=dr) kn p]
      change -1*m.w.v r = -(2*(1/2*m.w.v r))
      ring
    have z : m.w.dd r = 0 := (linear_dd d dr k r).2
    change -1*m.w.dd r ≤ 0
    rw [z,mul_zero]
  · refine ⟨(m.w.mul (Jet.square.add (Jet.constant (-κ)))).add (Jet.constant (1/16)),?_⟩
    intro r p
    refine ⟨?_,((stab _ p).2.w.mul ((Jet.square_at _).add (Jet.constant_at _ _))).add
      (Jet.constant_at _ _),?_⟩
    · simp only [sl.interp (dr:=dr) kn p]
      change m.w.v r*(r^2 + -κ)+1/16 = 2*(1/2*m.w.v r)*(r^2-κ)+1/16
      ring
    have z : m.w.dd r = 0 := (linear_dd d dr k r).2
    change m.w.dd r*(r^2 + -κ) + 2*m.w.d r*(2*r+0) + m.w.v r*(2+0) + 0 ≤ _
    rw [z]
    apply le_trans _ (mul_le_mul_of_nonneg_left (caps r p).mr (by norm_num : (0:ℝ) ≤ 2))
    change _ ≤ 2*(m.w.v r+2*r*m.w.d r)
    exact le_of_eq (by ring)

theorem interpolate10 {s : BasePart10} {i : ℕ} (h : l ≤ 9)
    (sl : Slab d k X) (size : X.hi-X.lo ≤ pitch d k l)
    (curve : SideCurved10 X d dr w s.σ s.κ)
    (lo : s.AtNode (fees d dr X.lo) w (eWord d k l) i X.lo)
    (hi : s.AtNode (fees d dr X.hi) w (eWord d k l) (i+1) X.hi)
    (hx : X.inside x) : s.Valid (fees d dr x) i (X.frac x) x := by
  have v := sl.valid
  have hS := scale_pos
  constructor
  · exact paid_lerp10 v hx curve.S (by unfold fs10; positivity)
      (fee_s10 h size v w) lo.S hi.S
  · exact paid_lerp10 v hx curve.U (by unfold fu10; positivity)
      (fee_u10 h size v w 2) lo.U hi.U
  · exact paid_lerp10 v hx curve.V (by unfold fu10; positivity)
      (fee_u10 h size v w 3) lo.V hi.V
  · exact paid_lerp10 v hx curve.Z (by unfold fu10; positivity)
      (fee_u10 h size v w 4) lo.Z hi.Z
  · have u := paid_lerp10 (a:=-s.wu i) (b:=-s.wu (i+1)) v hx curve.W
        (le_refl 0) (by simp [Segment.fee])
        (by rw [add_zero];exact neg_le_neg lo.W) (by rw [add_zero];exact neg_le_neg hi.W)
    change _ ≤ -(2*(fees d dr x).halfW) at u
    rw [show lerp (X.frac x) (-s.wu i) (-s.wu (i+1)) = -mean1 (X.frac x) s.wu i by
      unfold mean1 lerp;ring] at u
    exact neg_le_neg_iff.mp u
  · exact paid_lerp10 v hx curve.R (by unfold fw10; positivity)
      (fee_w10 h size v w) lo.R hi.R

theorem interval10 {t : Tables} {a rows : ℕ → ℕ} {s : BasePart10} {I i j : ℕ}
    (sn : Sensor d t a) (kn : knots d = true) (top : topology d = true)
    (aud : every (B4.audit d t rows) 87 = true) (bd : dr < 174)
    (sp : SpanOK d k l) (sj : j < 2^l) (eq : 8*I+i=k*2^l+j)
    (lo : s.AtNode (fees d dr (axis d l I i).lo) (atN (rows dr) 768 k)
      (eWord d k l) i (axis d l I i).lo)
    (hi : s.AtNode (fees d dr (axis d l I i).hi) (atN (rows dr) 768 k)
      (eWord d k l) (i+1) (axis d l I i).hi)
    (hx : (axis d l I i).inside x) :
    s.Valid (fees d dr x) i ((axis d l I i).frac x) x := by
  obtain ⟨sl,size⟩ := span_cell sp sj eq
  have c := side_curved10 kn sl (fun _ z => caps9 sn kn top aud bd sl z) s.σ s.κ
  exact interpolate10 sp.deep sl size c lo hi hx

end
end T31.Node
