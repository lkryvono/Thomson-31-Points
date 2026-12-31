module
public import T31.NodeCurve9
@[expose] public section
namespace T31.Node
open T31.One Lane Lane.Form Cert T31.Face
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

-- Real decodings of the oriented one-axis and universal node fields.
structure Eval9 where
  (sc U V Z w wr p q h α t u D : ℝ)

def eps9 : ℝ := 1/2^29

def Eval9.net (r : Eval9) :=
  r.sc + (r.U-2)*r.t + (r.V-2)*r.u + (r.Z-1)*r.D + r.wr*r.p - r.w*r.q + r.h*r.α

structure Close9 (r : Eval9) (x y z σ : ℝ) (a : Fees ℝ) (w : ℕ) : Prop where
  side : r.sc ≤ a.offset - σ + 6
  ul : 0 ≤ r.U
  us : r.U ≤ 4
  u0 : r.U ≤ a.u+2
  vl : 0 ≤ r.V
  vs : r.V ≤ 4
  v0 : r.V ≤ a.v+2
  zl : 0 ≤ r.Z
  zs : r.Z ≤ 2
  z0 : r.Z ≤ a.z+1
  td : |r.t - Jet.dot.v y| ≤ eps9
  ud : |r.u - Jet.dot.v z| ≤ eps9
  dd : |r.D - detR x y z| ≤ eps9
  yt : 0 ≤ Jet.dot.v y
  zt : 0 ≤ Jet.dot.v z
  own : r.wr*r.p - r.w*r.q ≤ -a.halfW * cosE x y z
  angle : r.h*r.α ≤ measuredP w * (angOwn y z).v x

theorem err9 {x y u v b : ℝ} (close : |x-y| ≤ eps9) (small : |u| ≤ b)
    (coef : u ≤ v) (pos : 0 ≤ y) : u*x ≤ v*y + b*eps9 := by
  have p := mul_le_mul small close (abs_nonneg _) ((abs_nonneg _).trans small)
  rw [← abs_mul] at p
  linarith only [(le_abs_self _).trans p,mul_le_mul_of_nonneg_right coef pos]

theorem Close9.estimate {r : Eval9} {x y z σ : ℝ} {a : Fees ℝ} {w : ℕ}
    (b : Close9 r x y z σ a w) :
    r.net ≤ (point a x y z).cost w - σ + 6 + 5*eps9 := by
  have u := err9 b.td (show |r.U-2| ≤ 2 by rw [abs_le];constructor <;> linarith [b.ul,b.us])
    (show r.U-2 ≤ a.u by linarith [b.u0]) b.yt
  have v := err9 b.ud (show |r.V-2| ≤ 2 by rw [abs_le];constructor <;> linarith [b.vl,b.vs])
    (show r.V-2 ≤ a.v by linarith [b.v0]) b.zt
  have t := err9 b.dd (show |r.Z-1| ≤ 1 by rw [abs_le];constructor <;> linarith [b.zl,b.zs])
    (show r.Z-1 ≤ a.z by linarith [b.z0]) (Real.sqrt_nonneg _)
  dsimp only [Eval9.net,point,TilePoint.cost]
  linarith only [u,v,t,b.side,b.own,b.angle]

theorem Close9.sum {r s t : Eval9} {x y z σ τ ρ : ℝ} {a b c : Fees ℝ} {i j k : ℕ}
    (p : Close9 r x y z σ a i) (q : Close9 s y z x τ b j) (v : Close9 t z x y ρ c k) :
    r.net + s.net + t.net ≤ bill a b c i j k x y z - (σ+τ+ρ) + 18 + 1/2^24 := by
  have u := p.estimate
  have w := q.estimate
  have l := v.estimate
  unfold eps9 at u w l
  unfold Form.bill
  linarith only [u,w,l]

def oriented (r : Eval9) (t : ℝ) :=
  (r.sc-4*t) + r.U*r.t + r.V*r.u + (r.Z-1)*r.D + r.wr*r.p - r.w*r.q + r.h*r.α

theorem same_t (r s t : Eval9) (a b c : ℝ)
    (u : r.t=b) (v : r.u=c) (w : s.t=c) (x : s.u=a) (y : t.t=a) (z : t.u=b) :
    oriented r a + oriented s b + oriented t c = r.net + s.net + t.net := by
  rw [oriented,oriented,oriented,Eval9.net,Eval9.net,Eval9.net,u,v,w,x,y,z]
  ring

theorem own_ok {x y z p q w wr h : ℝ}
    (hy : 0 < y) (hz : 0 < z) (a : 0 ≤ wr) (b : wr ≤ 2*h*x^2)
    (c : 0 ≤ h) (d : 2*h ≤ w)
    (e : p ≤ 1/(2*y*z)) (f : (y^2+z^2)/(2*y*z) ≤ q) :
    wr*p-w*q ≤ -h*cosE x y z := by
  have K : wr*p ≤ (2*h*x^2)*(1/(2*y*z)) :=
    (mul_le_mul_of_nonneg_left e a).trans (mul_le_mul_of_nonneg_right b (by positivity))
  have L := mul_le_mul d f (by positivity) (show 0 ≤ w by linarith)
  refine (sub_le_sub K L).trans_eq ?_
  unfold cosE
  field_simp
  ring

theorem angle_ok {l a x y : ℝ} (p : 0 ≤ x) (q : x ≤ y) (h : 0 ≤ a) (e : l ≤ a) :
    x*l ≤ y*a :=
  (mul_le_mul_of_nonneg_left e p).trans (mul_le_mul_of_nonneg_right q h)

def Corner9 (d : Data) (i : ℕ) (x y z rhs : ℝ) :=
  ∃ (r s t : Eval9) (σ τ ρ : ℝ),
    Close9 r x y z σ (fees d (dir d i 0) x) (weight d i 0) ∧
    Close9 s y z x τ (fees d (dir d i 1) y) (weight d i 1) ∧
    Close9 t z x y ρ (fees d (dir d i 2) z) (weight d i 2) ∧
    rhs - (σ+τ+ρ) + 18 + 1/2^24 ≤ r.net + s.net + t.net

theorem Corner9.ok {d : Data} {i : ℕ} {x y z rhs : ℝ} (h : Corner9 d i x y z rhs) :
    rhs ≤ billP d i x y z := by
  obtain ⟨_,_,_,_,_,_,r,s,t,h⟩ := h
  have u := h.trans (r.sum s t)
  unfold billP
  linarith only [u]

theorem eval_paid {d : Data} {i : ℕ} {X Y Z : Segment} {T p q r β : ℝ}
    (g : Charge X Y Z (billP d i) p q r) (b : 0 ≤ β)
    (c : ∀ x y z, X.ends x → Y.ends y → Z.ends z →
      Corner9 d i x y z (T+p+q+r+β*(H x y z+X.pen+Y.pen+Z.pen))) :
    Priced X Y Z (billP d i) T :=
  ⟨_,_,_,_,b,g,fun x y z u v w => (c x y z u v w).ok⟩

end
end T31.Node
