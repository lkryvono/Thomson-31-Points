module
public import T31.NodePitch9
public import T31.NodeValue9
public import T31.RawOwn
@[expose] public section
namespace T31.Node
open T31.One Lane Lane.Fix Cert T31.Face Lane.Form
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

structure Band9 where
  (lo hi : ℝ)
def Band9.has (g : Band9) (x : ℝ) := g.lo ≤ x ∧ x ≤ g.hi
def pp9 (x : ℝ) := max x 0
def nn9 (x : ℝ) := max (-x) 0
def Band9.eval (g : Band9) (u : ℝ) := pp9 u*g.hi - nn9 u*g.lo
def Band9.both (g : Band9) (u v : ℝ) :=
  pp9 u*pp9 g.hi + pp9 v*nn9 g.lo - nn9 v*nn9 g.hi - nn9 u*pp9 g.lo

theorem pos_neg9 (x : ℝ) : pp9 x - nn9 x = x := by
  unfold pp9 nn9
  cases le_total 0 x with
  | inl h => rw [max_eq_left h,max_eq_right (by linarith),sub_zero]
  | inr h => rw [max_eq_right h,max_eq_left (by linarith)];ring

theorem pp9_mono {x y : ℝ} (p : x ≤ y) : pp9 x ≤ pp9 y := max_le_max_right 0 p
theorem pp9_zero (x : ℝ) : 0 ≤ pp9 x := le_max_right _ _
theorem Band9.has.upper {x y u : ℝ} {g : Band9} (b : g.has y)
    (p : x ≤ u) (n : 0 ≤ y) : x*y ≤ g.eval u := by
  refine (mul_le_mul_of_nonneg_right p n).trans ?_
  calc
    u*y = pp9 u*y - nn9 u*y := by rw [← sub_mul,pos_neg9]
    _ ≤ _ := sub_le_sub (mul_le_mul_of_nonneg_left b.2 (pp9_zero u))
      (mul_le_mul_of_nonneg_left b.1 (pp9_zero (-u)))

theorem Band9.has.pair {x y u v : ℝ} {g : Band9} (b : g.has y)
    (a : x ≤ u) (c : -x ≤ v) : x*y ≤ g.both u v := by
  have P {r s t w : ℝ} (p : r ≤ t) (q : s ≤ w) :
      pp9 r * pp9 s ≤ pp9 t * pp9 w :=
    mul_le_mul (pp9_mono p) (pp9_mono q) (pp9_zero _) (pp9_zero _)
  calc
    x*y = pp9 x*pp9 y + nn9 x*nn9 y - pp9 x*nn9 y - nn9 x*pp9 y := by
      conv => lhs;rw [← pos_neg9 x,← pos_neg9 y]
      ring
    _ ≤ _ := sub_le_sub (sub_le_sub (add_le_add (P a b.2) (P c (neg_le_neg b.1)))
      (P (show -v ≤ x by linarith only [c]) (neg_le_neg b.2))) (P (neg_le_neg a) b.1)

structure Range9 where
  (tb tc D E P D2 : Band9)
  (qb qc al bl cl : ℝ)
structure Range9.atPoint (g : Range9) (r u v : ℝ) : Prop where
  tri : Triangle r u v
  tb : g.tb.has (Jet.dot.v u)
  tc : g.tc.has (Jet.dot.v v)
  tb0 : 0 ≤ Jet.dot.v u
  tc0 : 0 ≤ Jet.dot.v v
  D : g.D.has (detR r u v)
  E : g.E.has (curve1 u v r)
  P : g.P.has (1/(u*v))
  P0 : 0 ≤ 1/(u*v)
  D2 : g.D2.has ((detJet u v).dd r)
  qb : g.qb ≤ (v^2-u^2)/(r^3*v)
  qc : g.qc ≤ (u^2-v^2)/(r^3*u)
  al : (angOwn u v).dd r ≤ g.al
  bl : (angOff u v).dd r ≤ g.bl
  cl : (angOff v u).dd r ≤ g.cl

def Range9.main (g : Range9) (p : ℕ) :=
  lc p 1 + lc p 5 + g.tb.eval (lc p 2) + g.tc.eval (lc p 3) + g.D.eval (lc p 4)
    + g.E.both (2*lc p 9) (2*lc p 8) + g.P.eval (lc p 0)
variable {r u v : ℝ} {d : Data} {dr k p : ℕ} {g : Range9}
theorem Range9.own (h : g.atPoint r u v) (a : Caps d dr k p r) :
    ownCharge (jetForm d dr k) r u v ≤ g.main p := by
  have w := apay_eq d dr k r u v 1
  simp only [one_mul,mul_one,apay] at w
  rw [w]
  have e := h.E.pair (mul_le_mul_of_nonneg_left a.dh (by norm_num : (0:ℝ) ≤ 2))
    (show -(2*(model d dr k).z.d r) ≤ 2*lc p 8 by linarith only [a.dl])
  unfold main
  linarith only [e,h.P.upper a.mr h.P0,h.tb.upper a.A h.tb0,h.tc.upper a.B h.tc0,
    h.D.upper a.Z (Real.sqrt_nonneg _),a.C,a.R]

def Range9.near (g : Range9) (b c : Band9) := b.eval (-g.qb) + c.eval (-g.qc)

structure Weight9 (b : Band9) (x : ℝ) : Prop where
  inB : b.has x
  pos : 0 ≤ x

theorem Range9.other {b c : Fees ℝ} {wb wc : Band9} (h : g.atPoint r u v)
    (x : Weight9 wb (2*b.halfW)) (y : Weight9 wc (2*c.halfW)) :
    otherCharge b c r u v ≤ g.near wb wc := by
  refine le_trans ?_ (add_le_add (x.inB.upper (neg_le_neg h.qb) x.pos)
    (y.inB.upper (neg_le_neg h.qc) y.pos))
  unfold otherCharge
  exact le_of_eq (by ring)

def Range9.angles (g : Range9) (i j k : ℕ) :=
  measuredP i*g.al + measuredP j*g.bl + measuredP k*g.cl
theorem Range9.angle (h : g.atPoint r u v) (i j k : ℕ) :
    (angleJ (measuredP i) (measuredP j) (measuredP k) u v).dd r ≤ g.angles i j k := by
  have nn (a : ℕ) : 0 ≤ measuredP a := div_nonneg (Nat.cast_nonneg _) scale_pos.le
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left h.al (nn i))
    (mul_le_mul_of_nonneg_left h.bl (nn j))) (mul_le_mul_of_nonneg_left h.cl (nn k))

def Range9.alt (g : Range9) (a b c : ℕ) :=
  g.D2.both (lc a 7) (lc a 6) + g.D2.both (lc b 7) (lc b 6)
   + g.D2.both (lc c 7) (lc c 6) + lc b 11 + lc c 10

theorem Range9.height {db dc kb kc q s : ℕ} (h : g.atPoint r u v)
    (a : Caps d dr k p r) (b : Caps d db kb q u) (c : Caps d dc kc s v) :
    heightCharge (jetForm d dr k) (Form.sample (jetForm d db kb) u)
      (Form.sample (jetForm d dc kc) v) r u v ≤ g.alt p q s := by
  simp only [heightCharge,jetForm,Form.sample,alt]
  linarith only [h.D2.pair a.hi a.lo,h.D2.pair b.hi b.lo,h.D2.pair c.hi c.lo,b.bl,c.al]
end
end T31.Node
