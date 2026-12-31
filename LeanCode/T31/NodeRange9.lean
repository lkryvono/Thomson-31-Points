module
public import T31.NodeK9
public import T31.GripBox

@[expose] public section
/-! # Ranges of the geometric fields on a closed cell
`cellOK n o0 o1 o2 x0 x1 y0 y1 z0 z1` divides the cell `n` times into eight parts and compares, on every part, interval
enclosures of all fields of the curvature formula with the outer ranges `o0 o1 o2` of the three axes.
Lengths are integers in units of `10⁻¹¹`. -/
set_option Elab.async false
namespace T31.Node
open T31.One Lane Lane.Fix Cert T31.Face Lane.Form
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

structure Ints where
  (tb tc D E P D2 qb qc al bl cl : I)

def Ints.real (o : Ints) : Range9 :=
  ⟨⟨val o.tb.l,val o.tb.h⟩,⟨val o.tc.l,val o.tc.h⟩,⟨val o.D.l,val o.D.h⟩,⟨val o.E.l,val o.E.h⟩,⟨val o.P.l,val o.P.h⟩,
   ⟨val o.D2.l,val o.D2.h⟩,val o.qb.l,val o.qc.l,val o.al.h,val o.bl.h,val o.cl.h⟩

theorem bindN_eq (e : ℕ) (k : ℕ → Bool) : bindN e k = k e := by
  unfold bindN
  exact Eq.refl _

def withI (x : I) (k : I → Bool) : Bool := bindN x.l fun l => bindN x.h fun h => k ⟨l,h⟩
theorem withI_eq (x : I) (k : I → Bool) : withI x k = k x := by
  unfold withI
  rw [bindN_eq,bindN_eq]
def withS (x : SideBox) (k : SideBox → Bool) : Bool :=
  withI x.r fun r => withI x.x fun s => withI x.t fun t => k ⟨r,s,t⟩
theorem withS_eq (x : SideBox) (k : SideBox → Bool) : withS x k = k x := by
  unfold withS
  rw [withI_eq,withI_eq,withI_eq]

/-- second derivative of the angle opposite to side `b`, times `D`: `t = b.t`, `P = -(t_c - t_a t_b)/β`. -/
def offI (a : SideBox) (t bi F T P : I) : I :=
  subI (subI (negI (mulI (mulI a.r t) bi)) (mulI P F)) (mulI P T)

def axisI (a b c : SideBox) (Ga Gb Gc gi D di : I) (k : Ints → Bool) : Bool :=
  withI (inverse (iq a)) fun bi => withI (mulI a.r Ga) fun W => withI (mulI W gi) fun T =>
  withI (mulI (qB a) bi) fun F => withI (negI (mulI Gc bi)) fun Pb => withI (negI (mulI Gb bi)) fun Pc =>
  withI (inverse (ib a)) fun ci =>
  k ⟨b.t,c.t,D,mulI W di,inverse (ip b c),mulI (subI (subI Ga a.x) (mulI (mulI a.x (square Ga)) gi)) di,
    mulI (mulI (subI c.x b.x) ci) (inverse c.r),mulI (mulI (subI b.x c.x) ci) (inverse b.r),
    mulI (subI uno (mulI a.r T)) di,mulI (offI a b.t bi F T Pb) di,mulI (offI a c.t bi F T Pc) di⟩

def safe9 (a b c : SideBox) : Bool :=
  aboveI (iq a) && aboveI (ib a) && aboveI (ip b c) && aboveI b.r && aboveI c.r

variable {r u v : ℝ} {a b c : SideBox} {Ga Gb Gc gi D di : I} {o i : Ints}

theorem dot_nonneg {r : ℝ} (h : Bounded r) : 0 ≤ Jet.dot.v r := by
  dsimp only [Jet.dot]; nlinarith [h.1,h.2]

theorem of_mul {D x q : ℝ} (h : 0 < D) (e : D*x = q) : q*D⁻¹ = x := by
  rw [← e]; field_simp

theorem axisI_ok (x : Side a r) (y : Side b u) (z : Side c v) (R : Bounded r) (U : Bounded u) (V : Bounded v)
    (tri : Triangle r u v)
    (ga : E Ga (Jet.dot.v r-Jet.dot.v u*Jet.dot.v v) (122+122*122))
    (gb : E Gb (Jet.dot.v u-Jet.dot.v r*Jet.dot.v v) (122+122*122))
    (gc : E Gc (Jet.dot.v v-Jet.dot.v r*Jet.dot.v u) (122+122*122))
    (g : E gi (Lane.gram r u v)⁻¹ 1000) (root : E D (detR r u v) 1) (d : E di (detR r u v)⁻¹ 1000)
    (s : safe9 a b c = true) {k : Ints → Bool} (h : axisI a b c Ga Gb Gc gi D di k = true) :
    ∃ i : Ints, k i = true ∧ i.real.atPoint r u v := by
  simp only [axisI,withI_eq] at h
  refine ⟨_,h,?_⟩
  simp only [safe9,aboveI,Bool.and_eq_true,Nat.blt_eq] at s
  obtain ⟨⟨⟨⟨s1,s2⟩,s3⟩,s4⟩,s5⟩ := s
  have c1 : 0.519 ≤ r := R.1
  have c2 : r ≤ 1.0623 := R.2
  have b1 : 0.519 ≤ u := U.1
  have b2 : 0.519 ≤ v := V.1
  have r0 : 0 < r := by linarith
  have u0 : 0 < u := by linarith
  have v0 : 0 < v := by linarith
  have D0 : 0 < detR r u v := Real.sqrt_pos.mpr tri.det
  have beta : E (inverse (iq a)) (betaR r)⁻¹ 10 := by
    have P := x.len.mul (one.sub x.sq.half.half)
    rw [show r^2/2/2 = r^2/4 by ring] at P
    refine P.inv s1 ?_
    have a1 : (0.25:ℝ) ≤ 1 - r^2/4 := by nlinarith only [c1,c2]
    have T := mul_le_mul c1 a1 (by norm_num : (0:ℝ)≤0.25) r0.le
    norm_num;linarith only [T]
  have cube : E (inverse (ib a)) (r^2*r)⁻¹ 10 := by
    refine (x.sq.mul x.len).inv s2 ?_
    have T := mul_le_mul (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤0.519) c1 2) c1 (by norm_num) (sq_nonneg _)
    norm_num;linarith only [T]
  have ij : E (inverse (ip b c)) (u*v)⁻¹ 10 := by
    refine (y.len.mul z.len).inv s3 ?_
    have T := mul_le_mul b1 b2 (by norm_num : (0:ℝ)≤0.519) u0.le
    norm_num;linarith only [T]
  have ui : E (inverse b.r) u⁻¹ 10 := y.len.inv s4 (by norm_num;linarith only [b1])
  have vi : E (inverse c.r) v⁻¹ 10 := z.len.inv s5 (by norm_num;linarith only [b2])
  have W := x.len.mul ga
  have T := W.mul g
  have bd := one.sub (x.sq.mul three).half.half
  rw [show 1-r^2*3/2/2=betaD r by unfold betaD;ring] at bd
  have F := bd.mul beta
  have off {G t : I} {y' z' : ℝ} (gg : E G (z'-Jet.dot.v r*y') (122+122*122)) (tt : E t y' 122)
      (e : (Jet.dot.v r-y'*z') = Jet.dot.v r-Jet.dot.v u*Jet.dot.v v) :
      Enc (mulI (offI a t (inverse (iq a)) (mulI (qB a) (inverse (iq a))) (mulI (mulI a.r Ga) gi)
        (negI (mulI G (inverse (iq a))))) di) (qOther r y' z' (Lane.gram r u v) * (detR r u v)⁻¹) := by
    have pi := (gg.mul beta).neg
    have H := (((((x.len.mul tt).mul beta).neg).sub (pi.mul F)).sub (pi.mul T)).mul d
    refine Eq.mp (congrArg (Enc _) ?_) H.toEnc
    rw [← e]
    unfold qOther pOther
    ring
  have ob := off (y' := Jet.dot.v u) (z' := Jet.dot.v v) gc y.dot rfl
  have oc := off (y' := Jet.dot.v v) (z' := Jet.dot.v u) gb z.dot (by ring)
  have q0 := one.sub (x.len.mul T)
  have own := (q0.mul d).toEnc
  have e1 := ((W.mul d)).toEnc
  have e2 := (((ga.sub x.sq).sub ((x.sq.mul ga.sq).mul g)).mul d).toEnc
  have qb := (((z.sq.sub y.sq).mul cube).mul vi).toEnc
  have qc := (((y.sq.sub z.sq).mul cube).mul ui).toEnc
  have sw : Lane.gram r v u = Lane.gram r u v := by unfold Lane.gram Δ;ring
  have dw : detR r v u = detR r u v := by unfold detR;rw [sw]
  have iOwn := of_mul D0 (qOwn_id tri.det)
  have iB := of_mul D0 (qOther_id tri.start tri.stop tri.det)
  have iC : qOther r (Jet.dot.v v) (Jet.dot.v u) (Lane.gram r u v) * (detR r u v)⁻¹ = (angOff v u).dd r := by
    have h := qOther_id (u := v) (v := u) tri.start tri.stop (sw.symm ▸ tri.det)
    rw [sw,dw] at h
    exact of_mul D0 h
  rw [iB] at ob
  rw [iC] at oc
  rw [show 1 - r*(r*(Jet.dot.v r-Jet.dot.v u*Jet.dot.v v)*(Lane.gram r u v)⁻¹) =
    qOwn r (Jet.dot.v u) (Jet.dot.v v) (Lane.gram r u v) by unfold qOwn;ring,iOwn] at own
  have E1 : r*(Jet.dot.v r-Jet.dot.v u*Jet.dot.v v)*(detR r u v)⁻¹ = curve1 u v r := by
    change _ = halfGrad r u v/detR r u v
    rw [halfGrad,div_eq_mul_inv];ring
  rw [E1] at e1
  have E2 := det_curve tri.det
  rw [← E2] at e2
  refine ⟨tri,⟨y.dot.lo,y.dot.hi⟩,⟨z.dot.lo,z.dot.hi⟩,dot_nonneg U,dot_nonneg V,⟨root.lo,root.hi⟩,⟨e1.lo,e1.hi⟩,?_,?_,
    ⟨e2.lo,e2.hi⟩,?_,?_,own.hi,ob.hi,oc.hi⟩
  · rw [one_div];exact ⟨ij.lo,ij.hi⟩
  · positivity
  · refine qb.lo.trans_eq ?_
    field_simp
  · refine qc.lo.trans_eq ?_
    field_simp

/-- `i` lies inside the outer ranges `o`. -/
def within (o i : Ints) : Bool :=
  containsI o.tb i.tb && containsI o.tc i.tc && containsI o.D i.D && containsI o.E i.E && containsI o.P i.P &&
  containsI o.D2 i.D2 && Nat.ble o.qb.l i.qb.l && Nat.ble o.qc.l i.qc.l && Nat.ble i.al.h o.al.h &&
  Nat.ble i.bl.h o.bl.h && Nat.ble i.cl.h o.cl.h

theorem band_mono {o i : I} {x : ℝ} (h : containsI o i = true) (p : (Band9.mk (val i.l) (val i.h)).has x) :
    (Band9.mk (val o.l) (val o.h)).has x := by
  simp only [containsI,Bool.and_eq_true,Nat.ble_eq] at h
  exact ⟨(val_mono h.1).trans p.1,p.2.trans (val_mono h.2)⟩

theorem within_ok (h : within o i = true) (p : i.real.atPoint r u v) : o.real.atPoint r u v := by
  simp only [within,Bool.and_eq_true,Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩,h9⟩,h10⟩,h11⟩ := h
  exact ⟨p.tri,band_mono h1 p.tb,band_mono h2 p.tc,p.tb0,p.tc0,band_mono h3 p.D,band_mono h4 p.E,
    band_mono h5 p.P,p.P0,band_mono h6 p.D2,(val_mono h7).trans p.qb,(val_mono h8).trans p.qc,
    p.al.trans (val_mono h9),p.bl.trans (val_mono h10),p.cl.trans (val_mono h11)⟩

/-- Newton steps for a square root; the result is checked by `rootOK`. -/
def newt (n : ℕ) (k : ℕ → Bool) : ℕ → ℕ → Bool
  | 0,x => k x
  | f+1,x => bindN (Nat.div (Nat.add x (Nat.div n x)) 2) (newt n k f)
theorem newt_ok {n : ℕ} {k : ℕ → Bool} : ∀ {f x : ℕ}, newt n k f x = true → ∃ y, k y = true
  | 0,x,h => ⟨x,h⟩
  | f+1,_,h => newt_ok (f := f) h

def inside9 (a : SideBox) : Bool :=
  Nat.ble (big+51900000000) a.r.l && Nat.ble a.r.h (big+106230000000)

/-- the three axes, once the interval `D` of the root is known -/
def tileD (o0 o1 o2 : Ints) (a b c : SideBox) (g D : I) : Bool :=
  rootOK g D && withI (inverse g) fun gi => withI (inverse D) fun di =>
  withI (cof a b c) fun Ga => withI (cof b c a) fun Gb => withI (cof c a b) fun Gc =>
  axisI a b c Ga Gb Gc gi D di (within o0) && axisI b c a Gb Gc Ga gi D di (within o1) &&
  axisI c a b Gc Ga Gb gi D di (within o2)

def tile (o0 o1 o2 : Ints) (a b c : SideBox) : Bool :=
  inside9 a && inside9 b && inside9 c && safe9 a b c && safe9 b c a && safe9 c a b &&
  withI (gMeet a b c) fun g => Nat.blt (big+100000000) g.l &&
  bindN (Nat.mul (Nat.sub g.l big) unit) fun n => bindN (Nat.mul (Nat.sub g.h big) unit) fun m =>
  newt n (fun s => newt m (fun t =>
    withI ⟨Nat.sub (Nat.add big s) 1,Nat.add (Nat.add big t) 1⟩ (tileD o0 o1 o2 a b c g)) 3 s) 6
    (Nat.add (Nat.mul 2 (Nat.sub g.l big)) 12500000000)

structure Three (o0 o1 o2 : Ints) (r u v : ℝ) : Prop where
  x : o0.real.atPoint r u v
  y : o1.real.atPoint u v r
  z : o2.real.atPoint v r u

theorem turnE {G : I} {p q s : ℝ} {m : ℕ} (h : E G (p-q*s) m) : E G (p-s*q) m := by rwa [mul_comm s q]

theorem tileD_ok {o0 o1 o2 : Ints} {g : I} (x : Side a r) (y : Side b u) (z : Side c v)
    (R : Bounded r) (U : Bounded u) (V : Bounded v)
    (s0 : safe9 a b c = true) (s1 : safe9 b c a = true) (s2 : safe9 c a b = true)
    (eg : g = gMeet a b c) (hg : Nat.blt (big+100000000) g.l = true)
    (h : tileD o0 o1 o2 a b c g D = true) : Three o0 o1 o2 r u v := by
  subst eg
  unfold tileD at h
  simp only [withI_eq,Bool.and_eq_true] at h
  obtain ⟨rt,⟨kx,ky⟩,kz⟩ := h
  simp only [gMeet] at hg
  have hg2 := Nat.blt_eq.mp hg
  have p := meet_data x y z R U V hg2 rt
  have p1 := p.rotate
  have p2 := p1.rotate
  have ga := cof_box x y z
  have gb := cof_box y z x
  have gc := cof_box z x y
  obtain ⟨i0,a0,b0⟩ := axisI_ok x y z R U V p.tri ga (turnE gb) gc p.gi p.root p.di s0 kx
  obtain ⟨i1,a1,b1⟩ := axisI_ok y z x U V R p1.tri gb (turnE gc) ga p1.gi p1.root p1.di s1 ky
  obtain ⟨i2,a2,b2⟩ := axisI_ok z x y V R U p2.tri gc (turnE ga) gb p2.gi p2.root p2.di s2 kz
  exact ⟨within_ok a0 b0,within_ok a1 b1,within_ok a2 b2⟩

theorem inside9_ok (h : inside9 a = true) (x : Side a r) : Bounded r := by
  unfold inside9 at h
  have q := Bool.and_eq_true_iff.mp h
  exact bounded_len (Nat.le_of_ble_eq_true q.1) (Nat.le_of_ble_eq_true q.2) x

theorem tile_ok {o0 o1 o2 : Ints} (x : Side a r) (y : Side b u) (z : Side c v)
    (h : tile o0 o1 o2 a b c = true) : Three o0 o1 o2 r u v := by
  unfold tile at h
  rw [Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,s0⟩,s1⟩,s2⟩,h⟩ := h
  rw [withI_eq,Bool.and_eq_true] at h
  obtain ⟨hg,h⟩ := h
  rw [bindN_eq,bindN_eq] at h
  obtain ⟨s,h⟩ := newt_ok h
  obtain ⟨t,h⟩ := newt_ok h
  rw [withI_eq] at h
  exact tileD_ok x y z (inside9_ok h1 x) (inside9_ok h2 y) (inside9_ok h3 z) s0 s1 s2 rfl hg h

def spanBox9 (x y : ℕ) : SideBox := sideBox (iv x y)
def inTicks (x y : ℕ) (r : ℝ) : Prop := (x:ℝ)/scale ≤ r ∧ r ≤ (y:ℝ)/scale

/-- the cell, halved `n` times in every direction -/
def cellOK (o0 o1 o2 : Ints) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0,x0,x1,y0,y1,z0,z1 => Nat.ble x1 200000000000 && Nat.ble y1 200000000000 && Nat.ble z1 200000000000 &&
    withS (spanBox9 x0 x1) fun a => withS (spanBox9 y0 y1) fun b => withS (spanBox9 z0 z1) fun c => tile o0 o1 o2 a b c
  | n+1,x0,x1,y0,y1,z0,z1 =>
    bindN (Nat.div (Nat.add x0 x1) 2) fun x => bindN (Nat.div (Nat.add y0 y1) 2) fun y =>
    bindN (Nat.div (Nat.add z0 z1) 2) fun z =>
    cellOK o0 o1 o2 n x0 x y0 y z0 z && cellOK o0 o1 o2 n x0 x y0 y z z1 &&
    cellOK o0 o1 o2 n x0 x y y1 z0 z && cellOK o0 o1 o2 n x0 x y y1 z z1 &&
    cellOK o0 o1 o2 n x x1 y0 y z0 z && cellOK o0 o1 o2 n x x1 y0 y z z1 &&
    cellOK o0 o1 o2 n x x1 y y1 z0 z && cellOK o0 o1 o2 n x x1 y y1 z z1

theorem side_inTicks {x y : ℕ} {r : ℝ} (h : inTicks x y r) (b : y ≤ 200000000000) : Side (spanBox9 x y) r := by
  refine side_of (E.iv _ _ h.1 h.2 ?_)
  have lo : 0 ≤ r := le_trans (div_nonneg (Nat.cast_nonneg _) scale_pos.le) h.1
  rw [abs_of_nonneg lo]
  refine h.2.trans ?_
  rw [div_le_iff₀ scale_pos]
  have := (Nat.cast_le (α := ℝ)).mpr b
  refine this.trans ?_
  norm_num [scale]

theorem inTicks_split {x y r} (m : ℕ) (h : inTicks x y r) : inTicks x m r ∨ inTicks m y r := by
  rcases le_total r ((m:ℝ)/scale) with p | p
  · exact .inl ⟨h.1,p⟩
  · exact .inr ⟨p,h.2⟩

theorem cellOK_ok {o0 o1 o2 : Ints} : ∀ (n : ℕ) {x0 x1 y0 y1 z0 z1 : ℕ}, cellOK o0 o1 o2 n x0 x1 y0 y1 z0 z1 = true →
    ∀ r u v : ℝ, inTicks x0 x1 r → inTicks y0 y1 u → inTicks z0 z1 v → Three o0 o1 o2 r u v
  | 0,x0,x1,y0,y1,z0,z1,h,r,u,v,hr,hu,hv => by
    simp only [cellOK,withS_eq,Bool.and_eq_true,Nat.ble_eq] at h
    exact tile_ok (side_inTicks hr h.1.1.1) (side_inTicks hu h.1.1.2) (side_inTicks hv h.1.2) h.2
  | n+1,x0,x1,y0,y1,z0,z1,h,r,u,v,hr,hu,hv => by
    simp only [cellOK,bindN_eq,Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩ := h
    rcases inTicks_split (Nat.div (Nat.add x0 x1) 2) hr with X | X <;> rcases inTicks_split (Nat.div (Nat.add y0 y1) 2) hu with Y | Y <;>
      rcases inTicks_split (Nat.div (Nat.add z0 z1) 2) hv with Z | Z
    · exact cellOK_ok n h1 r u v X Y Z
    · exact cellOK_ok n h2 r u v X Y Z
    · exact cellOK_ok n h3 r u v X Y Z
    · exact cellOK_ok n h4 r u v X Y Z
    · exact cellOK_ok n h5 r u v X Y Z
    · exact cellOK_ok n h6 r u v X Y Z
    · exact cellOK_ok n h7 r u v X Y Z
    · exact cellOK_ok n h8 r u v X Y Z
end
end T31.Node
