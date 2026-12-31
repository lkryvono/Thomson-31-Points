module
public import T31.GeoFee10
public import T31.NodeLift9
@[expose] public section
/-! # From the numbers of one tile to the interpolated tables on a cell of the tile -/
namespace T31.Node
open T31.One Lane Lane.Form Cert T31.Face CaseGeometry
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 8192
set_option linter.all false

theorem angle_comm (t a b : ℝ) : angle t a b = angle t b a := by
  unfold angle;rw [mul_comm a b,mul_comm (1-a^2)]
theorem det_turn (x y z : ℝ) : detR x y z = detR y z x := by unfold detR;rw [gram_turn]
theorem det_flip (x y z : ℝ) : detR x y z = detR y x z := by
  unfold detR;rw [show Lane.gram x y z = Lane.gram y x z by unfold Lane.gram Δ;ring]
theorem dq_turn (x y z : ℝ) : dq x y z = dq y z x := by unfold dq;ring
theorem dq_flip (x y z : ℝ) : dq x y z = dq y x z := by unfold dq;ring

theorem lt_two {y : ℝ} (h : (Jet.dot.v y)^2 < 1) (p : 0 < y) : y < 2 := by
  by_contra q
  have a : 4 ≤ y^2 := by nlinarith only [not_lt.mp q]
  have e : Jet.dot.v y = 1-y^2/2 := rfl
  rw [e] at h
  nlinarith only [a,h]

theorem InR.pos {r : ℝ} (h : InR r) : 0 < r := by linarith [h.1]
theorem InR.sq {r : ℝ} (h : InR r) : (co r)^2 < 1 := by nlinarith only [h.lo,h.hi]
theorem tri_of {x y z : ℝ} (a : InR x) (b : InR y) (c : InR z) (d : 0 < Lane.gram x y z) : Triangle x y z :=
  ⟨a.pos,by linarith [a.2],b.pos,c.pos,a.sq,b.sq,c.sq,d⟩

theorem Segment.Valid.inR {I : Segment} (h : I.Valid) {x : ℝ} (m : I.inside x) : InR x :=
  ⟨h.1.trans m.1,m.2.trans h.2.2⟩

def TriAll (I J K : Segment) (dm : ℕ) : Prop := ∀ x y z, I.inside x → J.inside y → K.inside z →
  Triangle x y z ∧ (dm:ℝ)/qr ≤ detR x y z

/-- the least value of `D` at the corners of the tile holds on the tile -/
theorem triAll {I J K : Segment} {dm : ℕ} (hI : I.Valid) (hJ : J.Valid) (hK : K.Valid) (p : 0 < dm)
    (e : ∀ x y z, I.ends x → J.ends y → K.ends z → (dm:ℝ)/qr ≤ detR x y z) : TriAll I J K dm := by
  have d0 : 0 < (dm:ℝ)/qr := by have : (0:ℝ) < dm := by exact_mod_cast p
                                positivity
  intro x y z hx hy hz
  have g : ((dm:ℝ)/qr)^2 ≤ Lane.gram x y z := by
    refine gram_low hI.pos hJ.pos hK.pos (fun x y z a b c => ?_) x y z hx hy hz
    have h := e x y z a b c
    have q : 0 < Lane.gram x y z := Real.sqrt_pos.mp (d0.trans_le h)
    exact (pow_le_pow_left₀ d0.le h 2).trans_eq (Real.sq_sqrt q.le)
  exact ⟨tri_of (hI.inR hx) (hJ.inR hy) (hK.inR hz) ((by positivity : (0:ℝ) < _).trans_le g),Real.le_sqrt_of_sq_le g⟩

theorem TriAll.turn {I J K : Segment} {dm : ℕ} (h : TriAll I J K dm) : TriAll J K I dm := by
  intro y z x hy hz hx
  obtain ⟨t,d⟩ := h x y z hx hy hz
  exact ⟨⟨t.left,lt_two t.lo t.left,t.right,t.start,t.lo,t.hi,t.mid,by rw [← gram_turn];exact t.det⟩,
    by rw [← det_turn];exact d⟩

/-- a cell of a tile -/
structure InTile (A : ℕ → ℝ) (i : ℕ) (I : Segment) (W : ℕ) : Prop where
  up : A i < A (i+1)
  lo : I.lo ≤ A i
  hi : A (i+1) ≤ I.hi
  w : (A (i+1)-A i)^2/8 ≤ (W:ℝ)/2^50

theorem InTile.mem {A i I W} (h : InTile A i I W) {x : ℝ} (m : x ∈ Set.Icc (A i) (A (i+1))) : I.inside x :=
  ⟨h.lo.trans m.1,m.2.trans h.hi⟩

/-- one axis of a tile -/
structure Tile10 where
  (i lo hi s r c1 ch cl : ℕ)
structure Tile10.OK (T : Tile10) (I : Segment) : Prop where
  seg : I.Valid
  cos : ∀ x, I.inside x → Cos T.lo T.hi (co x)
  s : ∀ x, I.inside x → qr^2*(1-co x^2) ≤ T.s
  r : ∀ x, I.inside x → (T.r:ℝ) ≤ qr^2*(1-co x^2)
  rat : Rat3 T.lo T.hi T.c1 T.ch T.cl

theorem curve_of_num {o D : ℝ} {N dm : ℕ} (d : 0 < dm) (h : (dm:ℝ)/qr ≤ D) (e : qr^5*(o*D^3) ≤ N) :
    o ≤ (N:ℝ)/(qr^2*(dm:ℝ)^3) := by
  have d0 : (0:ℝ) < dm := by exact_mod_cast d
  have qp : (0:ℝ) < qr := by norm_num
  rw [le_div_iff₀ (by positivity)]
  rcases le_total o 0 with u|u
  · exact (mul_nonpos_of_nonpos_of_nonneg u (by positivity)).trans (nn _)
  have a := pow_le_pow_left₀ (by positivity) h 3
  have b := mul_le_mul_of_nonneg_left a u
  have c := mul_le_mul_of_nonneg_left b (show 0 ≤ qr^5 by positivity)
  refine le_trans (le_of_eq ?_) (c.trans e)
  field_simp

theorem fee_total {N0 N1 N2 W0 W1 W2 dm e : ℕ} (d : 0 < dm) {w0 w1 w2 : ℝ}
    (h0 : w0 ≤ (W0:ℝ)/2^50) (h1 : w1 ≤ (W1:ℝ)/2^50) (h2 : w2 ≤ (W2:ℝ)/2^50)
    (h : N0*W0+N1*W1+N2*W2 ≤ e*dm^3*2^16*QQ^2) :
    (N0:ℝ)/(qr^2*(dm:ℝ)^3)*w0 + (N1:ℝ)/(qr^2*(dm:ℝ)^3)*w1 + (N2:ℝ)/(qr^2*(dm:ℝ)^3)*w2 ≤ f34 e := by
  have d0 : (0:ℝ) < dm := by exact_mod_cast d
  have h' : ((N0*W0+N1*W1+N2*W2:ℕ):ℝ) ≤ ((e*dm^3*2^16*QQ^2:ℕ):ℝ) := by exact_mod_cast h
  push_cast [QQ_eq] at h'
  have k (N : ℕ) : 0 ≤ (N:ℝ)/(qr^2*(dm:ℝ)^3) := by positivity
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left h0 (k _)) (mul_le_mul_of_nonneg_left h1 (k _)))
    (mul_le_mul_of_nonneg_left h2 (k _))).trans ?_
  unfold f34
  have p : 0 < qr^2*(dm:ℝ)^3 := by positivity
  rw [show (N0:ℝ)/(qr^2*(dm:ℝ)^3)*((W0:ℝ)/2^50) + (N1:ℝ)/(qr^2*(dm:ℝ)^3)*((W1:ℝ)/2^50) + (N2:ℝ)/(qr^2*(dm:ℝ)^3)*((W2:ℝ)/2^50)
    = (N0*W0+N1*W1+N2*W2)/(qr^2*(dm:ℝ)^3)/2^50 by ring,div_le_iff₀ (by positivity),div_le_iff₀ p]
  refine h'.trans (le_of_eq ?_)
  norm_num;ring

variable {A B C : ℕ → ℝ} {i j k : ℕ} {I J K : Segment} {W0 W1 W2 dm e gq : ℕ} {X Y Z : Tile10} {V : ℕ → ℕ → ℕ → ℝ}
  {x y z : ℝ}

/-- interpolation with one lowered value per cell -/
theorem cell_low {f : ℝ → ℝ → ℝ → ℝ} {a b c e : ℝ}
    (hx : x ∈ Set.Icc (A i) (A (i+1))) (hy : y ∈ Set.Icc (B j) (B (j+1))) (hz : z ∈ Set.Icc (C k) (C (k+1)))
    (lx : A i < A (i+1)) (ly : B j < B (j+1)) (lz : C k < C (k+1))
    (h1 : ∀ y ∈ Set.Icc (B j) (B (j+1)), ∀ z ∈ Set.Icc (C k) (C (k+1)), Curved (fun x => f x y z) (A i) (A (i+1)) a)
    (h2 : ∀ x ∈ Set.Icc (A i) (A (i+1)), ∀ z ∈ Set.Icc (C k) (C (k+1)), Curved (fun y => f x y z) (B j) (B (j+1)) b)
    (h3 : ∀ x ∈ Set.Icc (A i) (A (i+1)), ∀ y ∈ Set.Icc (B j) (B (j+1)), Curved (fun z => f x y z) (C k) (C (k+1)) c)
    (a0 : 0 ≤ a) (b0 : 0 ≤ b) (c0 : 0 ≤ c)
    (fee : a*((A (i+1)-A i)^2/8) + b*((B (j+1)-B j)^2/8) + c*((C (k+1)-C k)^2/8) ≤ e)
    (hV : Corners i j k fun p q r => V p q r + e ≤ f (A p) (B q) (C r)) :
    lerp3 (T31.Face.pos (A i) (A (i+1)) x) (T31.Face.pos (B j) (B (j+1)) y) (T31.Face.pos (C k) (C (k+1)) z) V i j k
      ≤ f x y z := by
  have g := curved3 (f := f) hx hy hz lx ly h1 h2 h3
  have m := lerp3_mono (pos_mem lx hx) (pos_mem ly hy) (pos_mem lz hz) hV
  rw [lerp3_add,lerp3_const] at m
  have u1 := mul_le_mul_of_nonneg_left (bump_le (A i) (A (i+1)) x) a0
  have u2 := mul_le_mul_of_nonneg_left (bump_le (B j) (B (j+1)) y) b0
  have u3 := mul_le_mul_of_nonneg_left (bump_le (C k) (C (k+1)) z) c0
  linarith only [g,m,u1,u2,u3,fee]

theorem Gq.turn {gq : ℕ} {x y z : ℝ} (h : Gq gq (dq x y z)) : Gq gq (dq y z x) := by rw [← dq_turn];exact h

/-- the angle opposite to the first side, on a cell of the tile -/
theorem angle_cell (hX : X.OK I) (hY : Y.OK J) (hZ : Z.OK K) (tri : TriAll I J K dm) (d : 0 < dm)
    (G : ∀ x y z, I.inside x → J.inside y → K.inside z → Gq gq (dq (co x) (co y) (co z)))
    (a : InTile A i I W0) (b : InTile B j J W1) (c : InTile C k K W2)
    (fee : (ownN X.lo Y.lo Y.hi Z.lo Z.hi*QQ^3)*W0 + offN Y.lo Y.hi Y.c1 Y.ch Y.cl X.lo X.hi Z.lo Z.hi X.s X.r gq*W1 +
      offN Z.lo Z.hi Z.c1 Z.ch Z.cl X.lo X.hi Y.lo Y.hi X.s X.r gq*W2 ≤ e*dm^3*2^16*QQ^2)
    (hV : Corners i j k fun p q r => V p q r + f34 e ≤ (angOwn (B q) (C r)).v (A p))
    (hx : x ∈ Set.Icc (A i) (A (i+1))) (hy : y ∈ Set.Icc (B j) (B (j+1))) (hz : z ∈ Set.Icc (C k) (C (k+1))) :
    lerp3 (T31.Face.pos (A i) (A (i+1)) x) (T31.Face.pos (B j) (B (j+1)) y) (T31.Face.pos (C k) (C (k+1)) z) V i j k
      ≤ (angOwn y z).v x := by
  have p (N : ℕ) : 0 ≤ (N:ℝ)/(qr^2*(dm:ℝ)^3) := by positivity
  refine cell_low (f := fun x y z => (angOwn y z).v x) hx hy hz a.up b.up c.up ?_ ?_ ?_ (p _) (p _) (p _)
    (fee_total d a.w b.w c.w fee) hV
  · intro y hy z hz
    refine Jet.curved (f := angOwn y z) a.up (fun _ _ => rfl) (fun x hx => ?_) (fun x hx => ?_)
    · have t := (tri x y z (a.mem hx) (b.mem hy) (c.mem hz)).1
      exact angOwn_at t.lo t.hi t.det
    · obtain ⟨t,D⟩ := tri x y z (a.mem hx) (b.mem hy) (c.mem hz)
      refine curve_of_num d D ?_
      have D0 := det_pos t
      rw [own_curve t,div_mul_cancel₀ _ (by positivity)]
      have h := own_num (hX.cos x (a.mem hx)) (hY.cos y (b.mem hy)) (hZ.cos z (c.mem hz))
      have := mul_le_mul_of_nonneg_right h (show (0:ℝ) ≤ qr^3 by positivity)
      push_cast [QQ_eq]
      linarith only [this]
  · intro x hx z hz
    refine Jet.curved (f := angOff x z) b.up (fun _ _ => rfl) (fun y hy => ?_) (fun y hy => ?_)
    · have t := (tri x y z (a.mem hx) (b.mem hy) (c.mem hz)).1
      exact angOff_at t.lo t.hi t.det
    · obtain ⟨t,D⟩ := tri x y z (a.mem hx) (b.mem hy) (c.mem hz)
      have t' : Triangle y x z := ⟨t.left,lt_two t.lo t.left,t.start,t.right,t.lo,t.mid,t.hi,by
        rw [show Lane.gram y x z = Lane.gram x y z by unfold Lane.gram Δ;ring];exact t.det⟩
      refine curve_of_num d D ?_
      have D0 := det_pos t'
      have o := off_curve t'
      rw [eq_div_iff (by positivity)] at o
      rw [det_flip] at D ⊢
      have cy := hY.seg.inR (b.mem hy)
      have cx := hX.cos x (a.mem hx)
      have g := G x y z (a.mem hx) (b.mem hy) (c.mem hz)
      rw [dq_flip] at g
      exact off_num (hY.cos y (b.mem hy)) cx (hZ.cos z (c.mem hz)) hY.rat g (hX.s x (a.mem hx)) (hX.r x (a.mem hx))
        (by linarith only [cy.lo]) (by unfold offP at o;linear_combination o)
  · intro x hx y hy
    refine Jet.curved (f := angOff x y) c.up (fun z _ => angle_comm _ _ _) (fun z hz => ?_) (fun z hz => ?_)
    · have t := (tri x y z (a.mem hx) (b.mem hy) (c.mem hz)).1
      refine angOff_at t.hi t.lo ?_
      rw [show Lane.gram x z y = Lane.gram x y z by unfold Lane.gram Δ;ring];exact t.det
    · obtain ⟨t,D⟩ := tri x y z (a.mem hx) (b.mem hy) (c.mem hz)
      have t' : Triangle z x y := ⟨t.right,lt_two t.hi t.right,t.start,t.left,t.hi,t.mid,t.lo,by
        rw [gram_turn];exact t.det⟩
      refine curve_of_num d D ?_
      have D0 := det_pos t'
      have o := off_curve t'
      rw [eq_div_iff (by positivity)] at o
      rw [show detR x y z = detR z x y from (det_turn z x y).symm]
      have cz := hZ.seg.inR (c.mem hz)
      have g := G x y z (a.mem hx) (b.mem hy) (c.mem hz)
      rw [show dq (co x) (co y) (co z) = dq (co z) (co x) (co y) from (dq_turn _ _ _).symm] at g
      exact off_num (hZ.cos z (c.mem hz)) (hX.cos x (a.mem hx)) (hY.cos y (b.mem hy)) hZ.rat g (hX.s x (a.mem hx))
        (hX.r x (a.mem hx)) (by linarith only [cz.lo]) (by unfold offP at o;linear_combination o)

/-- the sum of the three angles is concave: no fee -/
theorem sum_cell (hI : I.Valid) (hJ : J.Valid) (hK : K.Valid) (tri : TriAll I J K dm)
    (a : InTile A i I W0) (b : InTile B j J W1) (c : InTile C k K W2)
    (hV : Corners i j k fun p q r => V p q r ≤ (angOwn (B q) (C r)).v (A p) + (angOwn (C r) (A p)).v (B q) +
      (angOwn (A p) (B q)).v (C r))
    (hx : x ∈ Set.Icc (A i) (A (i+1))) (hy : y ∈ Set.Icc (B j) (B (j+1))) (hz : z ∈ Set.Icc (C k) (C (k+1))) :
    lerp3 (T31.Face.pos (A i) (A (i+1)) x) (T31.Face.pos (B j) (B (j+1)) y) (T31.Face.pos (C k) (C (k+1)) z) V i j k
      ≤ (angOwn y z).v x + (angOwn z x).v y + (angOwn x y).v z := by
  have main {R U V' : Segment} (hR : R.Valid) (hU : U.Valid) (hV' : V'.Valid) (tr : TriAll R U V' dm) {a b : ℝ} (ab : a < b)
      (ha : R.lo ≤ a) (hb : b ≤ R.hi) {u v : ℝ} (hu : U.inside u) (hv : V'.inside v) :
      Curved (fun r => (angOwn u v).v r + (angOwn v r).v u + (angOwn r u).v v) a b 0 := by
    have m {r : ℝ} (hr : r ∈ Set.Icc a b) : R.inside r := ⟨ha.trans hr.1,hr.2.trans hb⟩
    refine Jet.curved (f := ((angOwn u v).add (angOff u v)).add (angOff v u)) ab (fun r _ => ?_) (fun r hr => ?_) (fun r hr => ?_)
    · change _ = (angOwn u v).v r + (angOff u v).v r + (angOff v u).v r
      rw [show (angOff u v).v r = (angOwn v r).v u from angle_comm _ _ _,show (angOff v u).v r = (angOwn r u).v v from rfl]
    · have t := (tr r u v (m hr) hu hv).1
      refine ((angOwn_at t.lo t.hi t.det).add (angOff_at t.mid t.hi ?_)).add (angOff_at t.mid t.lo ?_)
      · rw [show Lane.gram u r v = Lane.gram r u v by unfold Lane.gram Δ;ring];exact t.det
      · rw [show Lane.gram v r u = Lane.gram r u v by unfold Lane.gram Δ;ring];exact t.det
    · exact sum_concave (tr r u v (m hr) hu hv).1 (hR.inR (m hr)) (hU.inR hu) (hV'.inR hv)
  refine cell_low (f := fun x y z => (angOwn y z).v x + (angOwn z x).v y + (angOwn x y).v z) (e := 0) hx hy hz a.up b.up c.up
    ?_ ?_ ?_ le_rfl le_rfl le_rfl (by simp) (by simpa only [add_zero] using hV)
  · intro y hy z hz
    exact main hI hJ hK tri a.up a.lo a.hi (b.mem hy) (c.mem hz)
  · intro x hx z hz
    have h := main hJ hK hI tri.turn b.up b.lo b.hi (c.mem hz) (a.mem hx)
    refine Eq.mp (congrArg (fun f => Curved f _ _ _) (funext fun y => ?_)) h
    ring
  · intro x hx y hy
    have h := main hK hI hJ tri.turn.turn c.up c.lo c.hi (a.mem hx) (b.mem hy)
    refine Eq.mp (congrArg (fun f => Curved f _ _ _) (funext fun y => ?_)) h
    ring

/-- `D` is concave: no fee -/
theorem det_cell (hI : I.Valid) (hJ : J.Valid) (hK : K.Valid) (tri : TriAll I J K dm)
    (a : InTile A i I W0) (b : InTile B j J W1) (c : InTile C k K W2)
    (hV : Corners i j k fun p q r => V p q r ≤ detR (A p) (B q) (C r))
    (hx : x ∈ Set.Icc (A i) (A (i+1))) (hy : y ∈ Set.Icc (B j) (B (j+1))) (hz : z ∈ Set.Icc (C k) (C (k+1))) :
    lerp3 (T31.Face.pos (A i) (A (i+1)) x) (T31.Face.pos (B j) (B (j+1)) y) (T31.Face.pos (C k) (C (k+1)) z) V i j k
      ≤ detR x y z := by
  have main {R U V' : Segment} (hR : R.Valid) (hU : U.Valid) (hV' : V'.Valid) (tr : TriAll R U V' dm) {a b : ℝ} (ab : a < b)
      (ha : R.lo ≤ a) (hb : b ≤ R.hi) {u v : ℝ} (hu : U.inside u) (hv : V'.inside v) :
      Curved (fun r => detR r u v) a b 0 := by
    have m {r : ℝ} (hr : r ∈ Set.Icc a b) : R.inside r := ⟨ha.trans hr.1,hr.2.trans hb⟩
    exact Jet.curved (f := detJet u v) ab (fun r _ => rfl) (fun r hr => detJet_at (tr r u v (m hr) hu hv).1.det)
      (fun r hr => det_concave (tr r u v (m hr) hu hv).1 (hR.inR (m hr)) (hU.inR hu) (hV'.inR hv))
  refine cell_low (f := fun x y z => detR x y z) (e := 0) hx hy hz a.up b.up c.up
    ?_ ?_ ?_ le_rfl le_rfl le_rfl (by simp) (by simpa only [add_zero] using hV)
  · intro y hy z hz
    exact main hI hJ hK tri a.up a.lo a.hi (b.mem hy) (c.mem hz)
  · intro x hx z hz
    have h := main hJ hK hI tri.turn b.up b.lo b.hi (c.mem hz) (a.mem hx)
    exact Eq.mp (congrArg (fun f => Curved f _ _ _) (funext fun y => (det_turn x y z).symm)) h
  · intro x hx y hy
    have h := main hK hI hJ tri.turn.turn c.up c.lo c.hi (a.mem hx) (b.mem hy)
    exact Eq.mp (congrArg (fun f => Curved f _ _ _) (funext fun z => det_turn z x y)) h

/-- the upper table of `D` -/
theorem det_cell_up (hX : X.OK I) (hY : Y.OK J) (hZ : Z.OK K) (tri : TriAll I J K dm) (d : 0 < dm)
    (G : ∀ x y z, I.inside x → J.inside y → K.inside z → Gq gq (dq (co x) (co y) (co z)))
    (a : InTile A i I W0) (b : InTile B j J W1) (c : InTile C k K W2)
    (fee : detN X.lo Y.s Z.s Y.hi Z.hi gq*W0 + detN Y.lo Z.s X.s Z.hi X.hi gq*W1 +
      detN Z.lo X.s Y.s X.hi Y.hi gq*W2 ≤ e*dm^3*2^16*QQ^2)
    (hV : Corners i j k fun p q r => detR (A p) (B q) (C r) + f34 e ≤ V p q r)
    (hx : x ∈ Set.Icc (A i) (A (i+1))) (hy : y ∈ Set.Icc (B j) (B (j+1))) (hz : z ∈ Set.Icc (C k) (C (k+1))) :
    detR x y z ≤ lerp3 (T31.Face.pos (A i) (A (i+1)) x) (T31.Face.pos (B j) (B (j+1)) y)
      (T31.Face.pos (C k) (C (k+1)) z) V i j k := by
  have main {R U V' : Segment} {P Q S : Tile10} (hR : P.OK R) (hU : Q.OK U) (hV' : S.OK V') (tr : TriAll R U V' dm) {a b : ℝ}
      (GG : ∀ x y z, R.inside x → U.inside y → V'.inside z → Gq gq (dq (co x) (co y) (co z)))
      (ab : a < b) (ha : R.lo ≤ a) (hb : b ≤ R.hi) {u v : ℝ} (hu : U.inside u) (hv : V'.inside v) :
      Curved (fun r => -detR r u v) a b ((detN P.lo Q.s S.s Q.hi S.hi gq:ℕ)/(qr^2*(dm:ℝ)^3)) := by
    have m {r : ℝ} (hr : r ∈ Set.Icc a b) : R.inside r := ⟨ha.trans hr.1,hr.2.trans hb⟩
    refine Jet.curved (f := Jet.scale (-1) (detJet u v)) ab (fun r _ => ?_)
      (fun r hr => (detJet_at (tr r u v (m hr) hu hv).1.det).scale _) (fun r hr => ?_)
    · change -detR r u v = -1*detR r u v;ring
    · obtain ⟨t,D⟩ := tr r u v (m hr) hu hv
      refine curve_of_num d D ?_
      change qr^5*((-1*(detJet u v).dd r)*detR r u v^3) ≤ _
      have h := det_num (hR.cos r (m hr)) (hU.cos u hu) (hV'.cos v hv) (GG r u v (m hr) hu hv) (hU.s u hu) (hV'.s v hv)
      have e := det_dd t
      refine le_trans (le_of_eq ?_) h
      linear_combination (-qr^5)*e
  have p (N : ℕ) : 0 ≤ (N:ℝ)/(qr^2*(dm:ℝ)^3) := by positivity
  have low := cell_low (f := fun x y z => -detR x y z) (V := fun p q r => -1*V p q r) hx hy hz a.up b.up c.up
    (fun y hy z hz => main hX hY hZ tri G a.up a.lo a.hi (b.mem hy) (c.mem hz))
    (fun x hx z hz => by
      have h := main hY hZ hX tri.turn (fun y z x hy hz hx => (G x y z hx hy hz).turn) b.up b.lo b.hi (c.mem hz) (a.mem hx)
      exact Eq.mp (congrArg (fun f => Curved f _ _ _) (funext fun y => congrArg Neg.neg (det_turn x y z).symm)) h)
    (fun x hx y hy => by
      have h := main hZ hX hY tri.turn.turn (fun z x y hz hx hy => (G x y z hx hy hz).turn.turn) c.up c.lo c.hi (a.mem hx) (b.mem hy)
      exact Eq.mp (congrArg (fun f => Curved f _ _ _) (funext fun z => congrArg Neg.neg (det_turn z x y))) h)
    (p _) (p _) (p _) (fee_total d a.w b.w c.w fee)
    (fun a b c u v w => by have := hV a b c u v w;dsimp only at this ⊢;linarith only [this])
  rw [lerp3_mul] at low
  linarith only [low]

end
end T31.Node
