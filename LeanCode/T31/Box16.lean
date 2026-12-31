module
public import T31.P16Real
public import T31.ChordSum

@[expose] public section
namespace T31.Face.P16
noncomputable section
open Real CaseGeometry Jet Chord

variable {i j k : Branch} {X Y Z : Interval} {r u v : ℝ} {a b c : ℕ}

def alg (i j k : Branch) (r u v : ℝ) :=
  i.φ.dd r + i.β.dd r*(u^2+v^2) + 2*(j.β.v u+k.β.v v) +
  ((i.μ.mul Jet.square).dd r - i.μ.dd r*(u^2+v^2))/(u*v) +
  2*(u*j.μ.v u-v*k.μ.v v)*(u^2-v^2)/(r^3*u*v) + i.tr.dd r

structure Axis (i j k : Branch) (X Y Z : Interval) (m e K : ℝ) : Prop where
  smooth : ∀ r ∈ X.pts, i.At r
  bounds : ∀ r ∈ X.pts, ∀ u ∈ Y.pts, ∀ v ∈ Z.pts,
    let z := dot.v r
    let x := dot.v u
    let y := dot.v v
    0 < r ∧ 0 < u ∧ 0 < v ∧ z^2 < 1 ∧ x^2 < 1 ∧ y^2 < 1 ∧ 0 < Δ z x y ∧
    ∃ U A B : ℝ, alg i j k r u v ≤ U ∧ qs r x y ≤ A ∧
      |qi r x y| + |qj r x y| + |qj r y x| ≤ B ∧ U + (m*A + e*B)/Den r x y ≤ K

variable {m e A B D : ℝ}

theorem Axis.pure (ax : Axis i j k X Y Z m e A)
    (hm : 0 ≤ m) (he : 0 ≤ e)
    (hi : |i.w-m| ≤ e) (hj : |j.w-m| ≤ e) (hk : |k.w-m| ≤ e) :
    Branch.Pure i j k X Y Z A := by
  intro r hr u hu v hv
  obtain ⟨pr,pu,pv,hz,hx,hy,g,U,a,b,al,sq,mag,bd⟩ := ax.bounds r hr u hu v hv
  refine ⟨ax.smooth r hr,pr.ne',hz,hx,hy,g,?_⟩
  change (Branch.algebra i j k u v).dd r +
    (Branch.angular i j k (dot.v u) (dot.v v)).dd r ≤ A
  rw [Branch.algebra_dd _ _ _ pr.ne' pu.ne' pv.ne']
  exact (add_le_add al (angular_bound i j k pr hz g hm he hi hj hk sq mag)).trans bd

/-- All signed quantities below are expressed in table units. -/
structure Vertex where
  f : ℝ
  ta : ℝ
  tb : ℝ
  tc : ℝ
  aa : ℝ
  ab : ℝ
  ac : ℝ
def Vertex.Correct (q : Vertex) (i j k : Branch) (r u v : ℝ) :=
  let z := dot.v r
  let x := dot.v u
  let y := dot.v v
  q.f ≤ S*(i.raw r u v + j.raw u v r + k.raw v r u) ∧
  q.ta ≤ S*i.tr.v r ∧ q.tb ≤ S*j.tr.v u ∧ q.tc ≤ S*k.tr.v v ∧
  q.aa ≤ S*angle z x y ∧ q.ab ≤ S*angle x y z ∧ q.ac ≤ S*angle y z x

def Vertex.Pays (q : Vertex) (w t s fee loss : ℝ) :=
  S*(fee+loss) ≤ S*(q.f+q.ta+q.tb+q.tc) + w*q.aa + t*q.ab + s*q.ac

theorem Vertex.lower {q : Vertex} (h : q.Correct i j k r u v)
    {w t s fee loss : ℝ} (p : q.Pays w t s fee loss)
    (wi : S*i.w = w) (wj : S*j.w = t) (wk : S*k.w = s)
    (nw : 0 ≤ w) (nt : 0 ≤ t) (ns : 0 ≤ s) :
    (fee+loss)/S ≤ Branch.value i j k r u v := by
  subst w t s
  obtain ⟨f,ta,tb,tc,aa,ab,ac⟩ := h
  unfold Pays at p
  apply (div_le_iff₀ pos).mpr
  apply le_of_mul_le_mul_left _ pos
  simp only [Branch.value,Branch.side]
  linarith only [p,mul_le_mul_of_nonneg_left f pos.le,
    mul_le_mul_of_nonneg_left ta pos.le,mul_le_mul_of_nonneg_left tb pos.le,
    mul_le_mul_of_nonneg_left tc pos.le,mul_le_mul_of_nonneg_left aa nw,
    mul_le_mul_of_nonneg_left ab nt,mul_le_mul_of_nonneg_left ac ns]

variable {p : Price} {W : Wt} {T : Tr} {fee : ℤ} {loss : ℝ}

theorem one_box (hx : r ∈ X.pts) (hy : u ∈ Y.pts) (hz : v ∈ Z.pts)
    (ia : Fits i p W T a r) (jb : Fits j p W T b u) (kc : Fits k p W T c v)
    (hm : 0 ≤ m) (he : 0 ≤ e)
    (hi : |i.w-m| ≤ e) (hj : |j.w-m| ≤ e) (hk : |k.w-m| ≤ e)
    (nw : 0 ≤ (W (a/9):ℝ)) (nt : 0 ≤ (W (b/9):ℝ)) (ns : 0 ≤ (W (c/9):ℝ))
    (xa : Axis i j k X Y Z m e A) (yb : Axis j k i Y Z X m e B) (zc : Axis k i j Z X Y m e D)
    (hl : (X.err A + Y.err B + Z.err D)*S ≤ loss)
    (tips : ∀ x, X.tip x → ∀ y, Y.tip y → ∀ z, Z.tip z → ∃ q : Vertex,
      q.Correct i j k x y z ∧ q.Pays (W (a/9)) (W (b/9)) (W (c/9)) fee loss) :
    (fee:ℝ) ≤ score p W T a b c r u v := by
  have t := Branch.cell_lower (m := ((fee:ℝ)+loss)/S) hx hy hz
    (xa.pure hm he hi hj hk) (yb.pure hm he hj hk hi) (zc.pure hm he hk hi hj)
    (by
      intro x tx y ty z tz
      obtain ⟨q,h,g⟩ := tips x tx y ty z tz
      exact Vertex.lower h g ia.2.1 jb.2.1 kc.2.1 nw nt ns)
  rw [← physical ia jb kc]
  have z := mul_le_mul_of_nonneg_right t pos.le
  rw [sub_mul,sub_mul,sub_mul,div_mul_cancel₀ _ pos.ne'] at z
  linarith only [z,hl]
end
end T31.Face.P16
