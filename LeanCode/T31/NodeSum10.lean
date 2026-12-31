module
public import T31.NodeScalar10
@[expose] public section
/-! # Node grid v2: three sides and the angles
`Paid10` from the bounds of the three sides, the tables of the angles and the decoded balance. -/
namespace T31.Node
open T31.One Lane Lane.Form Cert T31.Face
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 8192

/-- `A` : sum of the three angles, `a0 a1 a2` : the angles opposite to the axes 0, 1, 2. -/
structure Angle10 where
  (A a0 a1 a2 : Grid10)
/-- `m` : least of the three prices, `e0 e1 e2` : prices minus `m`. -/
structure Rate10 where
  (m e0 e1 e2 : ℝ)

structure Angle10.Valid (g : Angle10) (i j k : ℕ) (p q r x y z : ℝ) : Prop where
  A : lerp3 p q r g.A i j k ≤ (angOwn y z).v x + (angOwn z x).v y + (angOwn x y).v z
  a0 : lerp3 p q r g.a0 i j k ≤ (angOwn y z).v x
  a1 : lerp3 p q r g.a1 i j k ≤ (angOwn z x).v y
  a2 : lerp3 p q r g.a2 i j k ≤ (angOwn x y).v z

structure Rate10.Valid (h : Rate10) (u v w : ℕ) : Prop where
  m : 0 ≤ h.m
  e0 : 0 ≤ h.e0
  e1 : 0 ≤ h.e1
  e2 : 0 ≤ h.e2
  b0 : h.m + h.e0 ≤ measuredP u
  b1 : h.m + h.e1 ≤ measuredP v
  b2 : h.m + h.e2 ≤ measuredP w

def Rate10.value (h : Rate10) (g : Angle10) : Grid10 := fun i j k =>
  h.m*g.A i j k + h.e0*g.a0 i j k + h.e1*g.a1 i j k + h.e2*g.a2 i j k

theorem own_nonneg (x y z : ℝ) : 0 ≤ (angOwn y z).v x := Real.arccos_nonneg _

theorem Rate10.Valid.bound {h : Rate10} {g : Angle10} {u v w i j k : ℕ} {p q r x y z : ℝ}
    (b : h.Valid u v w) (a : g.Valid i j k p q r x y z) :
    lerp3 p q r (h.value g) i j k ≤ measuredP u*(angOwn y z).v x + measuredP v*(angOwn z x).v y +
      measuredP w*(angOwn x y).v z := by
  unfold Rate10.value
  simp only [lerp3_add,lerp3_mul]
  linarith only [mul_le_mul_of_nonneg_left a.A b.m,mul_le_mul_of_nonneg_left a.a0 b.e0,
    mul_le_mul_of_nonneg_left a.a1 b.e1,mul_le_mul_of_nonneg_left a.a2 b.e2,
    mul_le_mul_of_nonneg_right b.b0 (own_nonneg x y z),mul_le_mul_of_nonneg_right b.b1 (own_nonneg y z x),
    mul_le_mul_of_nonneg_right b.b2 (own_nonneg z x y)]

/-- three sides, each with its own orientation of the universal tables -/
structure Trio10 where
  (s0 s1 s2 : Side10)
  (g0 g1 g2 : Geo10)
  (h : Rate10)
  (a : Angle10)

def Trio10.value (t : Trio10) : Grid10 := fun i j k =>
  t.s0.value t.g0 i j k + t.s1.value t.g1 j k i + t.s2.value t.g2 k i j + t.h.value t.a i j k

variable {t : Trio10} {a b c : Fees ℝ} {i j k u v w : ℕ} {p q r x y z : ℝ}

theorem Trio10.interp (t : Trio10) (i j k : ℕ) (p q r : ℝ) :
    lerp3 p q r t.value i j k = lerp3 p q r (t.s0.value t.g0) i j k + lerp3 q r p (t.s1.value t.g1) j k i +
      lerp3 r p q (t.s2.value t.g2) k i j + lerp3 p q r (t.h.value t.a) i j k := by
  unfold Trio10.value
  rw [lerp3_add,lerp3_add,lerp3_add,lerp3_rot q r p (t.s1.value t.g1) j k i,
    lerp3_rot p q r (fun i j k => t.s2.value t.g2 k i j) i j k]

theorem Trio10.bound (hp : p ∈ I01) (hq : q ∈ I01) (hr : r ∈ I01)
    (s0 : t.s0.Valid a i p x) (s1 : t.s1.Valid b j q y) (s2 : t.s2.Valid c k r z)
    (g0 : t.g0.Valid t.s0.κ i j k p q r x y z) (g1 : t.g1.Valid t.s1.κ j k i q r p y z x)
    (g2 : t.g2.Valid t.s2.κ k i j r p q z x y)
    (hh : t.h.Valid u v w) (ha : t.a.Valid i j k p q r x y z) :
    lerp3 p q r t.value i j k ≤ bill a b c u v w x y z + 6 - (t.s0.σ+t.s1.σ+t.s2.σ) := by
  rw [Trio10.interp]
  unfold Form.bill
  linarith only [side10 u hp hq hr s0 g0,side10 v hq hr hp s1 g1,side10 w hr hp hq s2 g2,hh.bound ha]

/-- Everything that a cell of the block needs, for all points of the cell. -/
structure Trio10.Cell (t : Trio10) (d : Data) (f : ℕ) (X Y Z : Segment) (i j k : ℕ) : Prop where
  vx : X.Valid
  vy : Y.Valid
  vz : Z.Valid
  s0 : ∀ x, X.inside x → t.s0.Valid (fees d (dir d f 0) x) i (X.frac x) x
  s1 : ∀ y, Y.inside y → t.s1.Valid (fees d (dir d f 1) y) j (Y.frac y) y
  s2 : ∀ z, Z.inside z → t.s2.Valid (fees d (dir d f 2) z) k (Z.frac z) z
  g0 : ∀ x y z, X.inside x → Y.inside y → Z.inside z →
    t.g0.Valid t.s0.κ i j k (X.frac x) (Y.frac y) (Z.frac z) x y z
  g1 : ∀ x y z, X.inside x → Y.inside y → Z.inside z →
    t.g1.Valid t.s1.κ j k i (Y.frac y) (Z.frac z) (X.frac x) y z x
  g2 : ∀ x y z, X.inside x → Y.inside y → Z.inside z →
    t.g2.Valid t.s2.κ k i j (Z.frac z) (X.frac x) (Y.frac y) z x y
  a : ∀ x y z, X.inside x → Y.inside y → Z.inside z →
    t.a.Valid i j k (X.frac x) (Y.frac y) (Z.frac z) x y z

theorem paid_trio {d : Data} {f slack : ℕ} {n : Addr} {T : ℝ}
    (h : t.Cell d f (axis d n.l n.x i) (axis d n.l n.y j) (axis d n.l n.z k) i j k)
    (e : t.h.Valid (weight d f 0) (weight d f 1) (weight d f 2))
    (g : Corners i j k fun a b c =>
      T + balance10 slack a b c + 6 - (t.s0.σ+t.s1.σ+t.s2.σ) ≤ t.value a b c) :
    Paid10 d (billP d f) T n slack i j k := by
  refine ⟨h.vx,h.vy,h.vz,fun x y z hx hy hz => ?_⟩
  have px := pos_mem h.vx.2.1 hx
  have py := pos_mem h.vy.2.1 hy
  have pz := pos_mem h.vz.2.1 hz
  have m := lerp3_mono px py pz (V := fun a b c => (T + 6 - (t.s0.σ+t.s1.σ+t.s2.σ)) + balance10 slack a b c)
    (W := t.value) (i := i) (j := j) (k := k) (fun a b c ha hb hc => by
      have := g a b c ha hb hc
      dsimp only
      linarith only [this])
  rw [lerp3_add,lerp3_const] at m
  have b := Trio10.bound px py pz (h.s0 x hx) (h.s1 y hy) (h.s2 z hz) (h.g0 x y z hx hy hz)
    (h.g1 x y z hx hy hz) (h.g2 x y z hx hy hz) e (h.a x y z hx hy hz)
  unfold billP GridAvg Segment.frac at *
  linarith only [m,b]

end
end T31.Node
