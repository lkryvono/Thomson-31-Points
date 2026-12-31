module
public import T31.GeoBlock10
@[expose] public section
/-! # `blockChk = true` implies `GeoSpec10` -/
namespace T31.Node
open T31.One Lane Lane.Form Cert T31.Face CaseGeometry
noncomputable section
set_option maxHeartbeats 6400000
set_option maxRecDepth 8192
set_option linter.all false
set_option exponentiation.threshold 60000

/-- the whole check; `L = 22 2^l`, `b = 8 B`, tiles of `2^m` cells -/
def blockChk (L m b0 b1 b2 : ℕ) (A0 A1 A2 : Axis10) (w : Wit10) (g : Node10.Geo) (ok z : ℕ) : Bool :=
  shapeChk g && wordChk w && tabChk (Nat.pow 2 m) g w && Nat.blt m 4 &&
  tcChk A0.x A0.wm (fun i => g64 g.t0 (Nat.mul 9 i)) (fun i => g64 g.c0 (Nat.mul 9 i)) &&
  tcChk A1.x A1.wm (fun i => g64 g.t1 (Nat.mul 1 i)) (fun i => g64 g.c1 (Nat.mul 1 i)) &&
  tcChk A2.x A2.wm (fun i => g64 g.t2 (Nat.mul 1 i)) (fun i => g64 g.c2 (Nat.mul 1 i)) &&
  pqChk A1.x A2.x A1.wm A2.wm (Nat.mul (A0.x.n 0) (A0.x.n 0)) (fun j k => g64 g.p0 (Nat.add (Nat.mul 9 j) (Nat.mul 1 k)))
    (fun j k => g64 g.q0 (Nat.add (Nat.mul 9 j) (Nat.mul 1 k))) &&
  pqChk A2.x A0.x A2.wm A0.wm (Nat.mul (A1.x.n 0) (A1.x.n 0)) (fun k i => g64 g.p1 (Nat.add (Nat.mul 81 i) (Nat.mul 1 k)))
    (fun k i => g64 g.q1 (Nat.add (Nat.mul 81 i) (Nat.mul 1 k))) &&
  pqChk A0.x A1.x A0.wm A1.wm (Nat.mul (A2.x.n 0) (A2.x.n 0)) (fun i j => g64 g.p2 (Nat.add (Nat.mul 81 i) (Nat.mul 9 j)))
    (fun i j => g64 g.q2 (Nat.add (Nat.mul 81 i) (Nat.mul 9 j))) &&
  hChk A0.x A1.x A2.x w.H && deadChk L b0 b1 b2 A0.x A1.x A2.x w.H z w.zH w.zF &&
  feeLoop (cmask m) ok A0 A1 A2 g.E0 g.E1 g.E2 w &&
  nodesChk A0.x A1.x A2.x w.Q1 w.Q2 w.Q3 w.Q4

variable {d : Data} {l B0 B1 B2 m : ℕ} {A0 A1 A2 : Axis10} {w : Wit10} {g : Node10.Geo} {ok z : ℕ}

theorem AxR.frac {X : AxG} {wm W dt B : ℕ} (h : AxR d l B X wm W dt) {i : ℕ} (hi : i<8) (q : 8*B+i < 22*2^l) (x : ℝ) :
    (axis d l B i).frac x = T31.Face.pos (X.r i) (X.r (i+1)) x := by
  change T31.Face.pos (at9 d l B i) (at9 d l B (i+1)) x = _
  rw [h.node i (by omega) q.le,h.node (i+1) (by omega) q]
theorem AxR.mem {X : AxG} {wm W dt B : ℕ} (h : AxR d l B X wm W dt) {i : ℕ} (hi : i<8) (q : 8*B+i < 22*2^l) {x : ℝ}
    (m : (axis d l B i).inside x) : x ∈ Set.Icc (X.r i) (X.r (i+1)) := by
  have a : at9 d l B i ≤ x ∧ x ≤ at9 d l B (i+1) := m
  rwa [h.node i (by omega) q.le,h.node (i+1) (by omega) q] at a
theorem AxR.kap {X : AxG} {wm W dt B : ℕ} (h : AxR d l B X wm W dt) (q : 8*B < 22*2^l) :
    κ10 d l B = ((X.n 0*X.n 0:ℕ):ℝ)/scale^2 := by
  unfold κ10
  rw [h.node 0 (by omega) (by omega)]
  unfold AxG.r
  push_cast;ring

/-- everything about one cell, in terms of the nodes `X.r` -/
structure CellR (g : Node10.Geo) (X Y Z : AxG) (i j k : ℕ) : Prop where
  A : ∀ x ∈ Set.Icc (X.r i) (X.r (i+1)), ∀ y ∈ Set.Icc (Y.r j) (Y.r (j+1)), ∀ z ∈ Set.Icc (Z.r k) (Z.r (k+1)),
    lerp3 (T31.Face.pos (X.r i) (X.r (i+1)) x) (T31.Face.pos (Y.r j) (Y.r (j+1)) y) (T31.Face.pos (Z.r k) (Z.r (k+1)) z)
      (fun i j k => fp28 ((digOf g).A i j k)) i j k ≤ (angOwn y z).v x + (angOwn z x).v y + (angOwn x y).v z
  a0 : ∀ x ∈ Set.Icc (X.r i) (X.r (i+1)), ∀ y ∈ Set.Icc (Y.r j) (Y.r (j+1)), ∀ z ∈ Set.Icc (Z.r k) (Z.r (k+1)),
    lerp3 (T31.Face.pos (X.r i) (X.r (i+1)) x) (T31.Face.pos (Y.r j) (Y.r (j+1)) y) (T31.Face.pos (Z.r k) (Z.r (k+1)) z)
      (fun i j k => fp28 ((digOf g).a0 i j k)) i j k ≤ (angOwn y z).v x
  a1 : ∀ x ∈ Set.Icc (X.r i) (X.r (i+1)), ∀ y ∈ Set.Icc (Y.r j) (Y.r (j+1)), ∀ z ∈ Set.Icc (Z.r k) (Z.r (k+1)),
    lerp3 (T31.Face.pos (X.r i) (X.r (i+1)) x) (T31.Face.pos (Y.r j) (Y.r (j+1)) y) (T31.Face.pos (Z.r k) (Z.r (k+1)) z)
      (fun i j k => fp28 ((digOf g).a1 i j k)) i j k ≤ (angOwn z x).v y
  a2 : ∀ x ∈ Set.Icc (X.r i) (X.r (i+1)), ∀ y ∈ Set.Icc (Y.r j) (Y.r (j+1)), ∀ z ∈ Set.Icc (Z.r k) (Z.r (k+1)),
    lerp3 (T31.Face.pos (X.r i) (X.r (i+1)) x) (T31.Face.pos (Y.r j) (Y.r (j+1)) y) (T31.Face.pos (Z.r k) (Z.r (k+1)) z)
      (fun i j k => fp28 ((digOf g).a2 i j k)) i j k ≤ (angOwn x y).v z
  Dl : ∀ x ∈ Set.Icc (X.r i) (X.r (i+1)), ∀ y ∈ Set.Icc (Y.r j) (Y.r (j+1)), ∀ z ∈ Set.Icc (Z.r k) (Z.r (k+1)),
    lerp3 (T31.Face.pos (X.r i) (X.r (i+1)) x) (T31.Face.pos (Y.r j) (Y.r (j+1)) y) (T31.Face.pos (Z.r k) (Z.r (k+1)) z)
      (fun i j k => fp28 ((digOf g).Dl i j k)) i j k ≤ detR x y z
  Dh : ∀ x ∈ Set.Icc (X.r i) (X.r (i+1)), ∀ y ∈ Set.Icc (Y.r j) (Y.r (j+1)), ∀ z ∈ Set.Icc (Z.r k) (Z.r (k+1)),
    detR x y z ≤ lerp3 (T31.Face.pos (X.r i) (X.r (i+1)) x) (T31.Face.pos (Y.r j) (Y.r (j+1)) y) (T31.Face.pos (Z.r k) (Z.r (k+1)) z)
      (fun i j k => fp28 ((digOf g).Dh i j k)) i j k
  E0 : ∀ b c, (b=j ∨ b=j+1) → (c=k ∨ c=k+1) → |fp28 ((digOf g).Dl (i+1) b c) - fp28 ((digOf g).Dl i b c)| ≤ 4*fp28 g.E0
  E1 : ∀ a c, (a=i ∨ a=i+1) → (c=k ∨ c=k+1) → |fp28 ((digOf g).Dl a (j+1) c) - fp28 ((digOf g).Dl a j c)| ≤ 4*fp28 g.E1
  E2 : ∀ a b, (a=i ∨ a=i+1) → (b=j ∨ b=j+1) → |fp28 ((digOf g).Dl a b (k+1)) - fp28 ((digOf g).Dl a b k)| ≤ 4*fp28 g.E2

theorem fp28_nonneg (a : ℕ) : 0 ≤ fp28 a := by unfold fp28;positivity
theorem f34_28 {a b : ℕ} (h : a*2^6 ≤ b) : fp28 a ≤ f34 b := by
  have : ((a*2^6:ℕ):ℝ) ≤ b := by exact_mod_cast h
  push_cast at this
  unfold fp28 f34
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  norm_num at this ⊢;linarith only [this]
theorem f34_add {a b c : ℕ} (h : a*2^6+c ≤ b) : fp28 a + f34 c ≤ f34 b := by
  have : ((a*2^6+c:ℕ):ℝ) ≤ b := by exact_mod_cast h
  push_cast at this
  unfold fp28 f34
  rw [show (a:ℝ)/2^28 + (c:ℝ)/2^34 = (a*2^6+c)/2^34 by ring]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  norm_num at this ⊢;linarith only [this]

theorem step_dl {a b E Q Q' : ℕ} {D D' : ℝ} (ha : a*2^6 ≤ Q) (ha' : Q ≤ a*2^6+63) (hb : b*2^6 ≤ Q') (hb' : Q' ≤ b*2^6+63)
    (d1 : f34 Q ≤ D) (d2 : D ≤ f34 (Q+1)) (e1 : f34 Q' ≤ D') (e2 : D' ≤ f34 (Q'+1)) (h : 2^34*|D'-D| + 64 ≤ 256*E) :
    |fp28 b - fp28 a| ≤ 4*fp28 E := by
  unfold f34 at d1 d2 e1 e2
  unfold fp28
  rw [div_le_iff₀ (by positivity)] at d1 e1
  rw [le_div_iff₀ (by positivity)] at d2 e2
  push_cast at d2 e2
  have q1 : (a:ℝ)*2^6 ≤ Q := by exact_mod_cast ha
  have q2 : (Q:ℝ) ≤ a*2^6+63 := by exact_mod_cast ha'
  have q3 : (b:ℝ)*2^6 ≤ Q' := by exact_mod_cast hb
  have q4 : (Q':ℝ) ≤ b*2^6+63 := by exact_mod_cast hb'
  rw [← sub_div,abs_div,abs_of_pos (show (0:ℝ) < 2^28 by positivity),div_le_iff₀ (by positivity),
    show 4*((E:ℝ)/2^28)*2^28 = 4*E by field_simp,abs_le]
  have a1 := le_abs_self (D'-D)
  have a2 := neg_abs_le (D'-D)
  generalize |D'-D| = u at *
  norm_num at *
  constructor <;> linarith only [a1,a2,d1,d2,e1,e2,q1,q2,q3,q4,h]

theorem stepT_real {xl xh al ah bl bh dt dm E : ℕ} {t t' a b D D' : ℝ} (h : stepT xl xh (al*bl) (ah*bh) dt dm E = true)
    (x : Cos xl xh t) (x' : Cos xl xh t') (y : Cos al ah a) (z : Cos bl bh b) (p : 0 < dm)
    (hD : (dm:ℝ)/qr ≤ D) (hD' : (dm:ℝ)/qr ≤ D') (s : D^2 = dq t a b) (s' : D'^2 = dq t' a b) (up : t' ≤ t)
    (hd : 2^34*(t-t') ≤ dt) : 2^34*|D'-D| + 64 ≤ 256*E := by
  have q0 : (0:ℝ) < qr := by norm_num
  have m1 := y.mul_low z
  have m2 := y.mul_high z
  have n (r : ℝ) (c : Cos xl xh r) : |qr^2*(r-a*b)| ≤
      ((Nat.add (Nat.sub (Nat.mul xh QQ) (al*bl)) (Nat.sub (ah*bh) (Nat.mul xl QQ)):ℕ):ℝ) := by
    rw [mul_sub]
    refine gap_abs ?_ ?_ m1 m2
    · push_cast [Nat.mul_eq,QQ_eq];linarith only [mul_le_mul_of_nonneg_right c.l q0.le]
    · push_cast [Nat.mul_eq,QQ_eq];linarith only [mul_le_mul_of_nonneg_right c.h q0.le]
  refine step_real q0 (by exact_mod_cast p) hD hD' s s' up hd (n t x) (n t' x') ?_
  unfold stepT at h
  generalize Nat.add (Nat.sub (Nat.mul xh QQ) (al*bl)) (Nat.sub (ah*bh) (Nat.mul xl QQ)) = N at *
  have h : ((dt*N+67108864*dm:ℕ):ℝ) ≤ ((268435456*E*dm:ℕ):ℝ) := by exact_mod_cast Nat.ble_eq.mp h
  push_cast at h
  norm_num
  linarith only [h]

/-- cosines of neighbouring nodes -/
theorem AxR.cos_step {X : AxG} {wm W dt B : ℕ} (h : AxR d l B X wm W dt) {i : ℕ} (hi : i<8) (q : 8*B+i < 22*2^l) :
    co (X.r (i+1)) ≤ co (X.r i) ∧ 2^34*(co (X.r i)-co (X.r (i+1))) ≤ dt := by
  have u0 := UU_pos
  constructor
  · refine co_anti (X.r_pos _) (div_le_div_of_nonneg_right ?_ scale_pos.le)
    exact_mod_cast (h.step i hi q).1.le
  · have k := h.dt i hi q
    rw [h.good.t i (by omega),h.good.t (i+1) (by omega)] at k
    refine le_of_mul_le_mul_right (a := UU) ?_ u0
    linarith only [k]

theorem cell_ok (h0 : AxisR d l B0 (2^m) A0) (h1 : AxisR d l B1 (2^m) A1) (h2 : AxisR d l B2 (2^m) A2) (hm : m<4)
    (N : nodesChk A0.x A1.x A2.x w.Q1 w.Q2 w.Q3 w.Q4 = true) (T : TabOK (2^m) g w)
    (F : feeLoop (cmask m) ok A0 A1 A2 g.E0 g.E1 g.E2 w = true) {i j k : ℕ} (hi : i<8) (hj : j<8) (hk : k<8) (b : bit ok i j k) :
    (8*B0+i < 22*2^l ∧ 8*B1+j < 22*2^l ∧ 8*B2+k < 22*2^l) ∧ CellR g A0.x A1.x A2.x i j k := by
  obtain ⟨X,mX,X1,X2⟩ := h0.cover i hi
  obtain ⟨Y,mY,Y1,Y2⟩ := h1.cover j hj
  obtain ⟨Z,mZ,Z1,Z2⟩ := h2.cover k hk
  obtain ⟨gq,f⟩ := feeLoop_ok rfl hm F b mX mY mZ X1 X2 Y1 Y2 Z1 Z2
  obtain ⟨X3,X4,X5⟩ := h0.tile X mX f.sx
  obtain ⟨Y3,Y4,Y5⟩ := h1.tile Y mY f.sy
  obtain ⟨Z3,Z4,Z5⟩ := h2.tile Z mZ f.sz
  have li : 8*B0+i < 22*2^l := by omega
  have lj : 8*B1+j < 22*2^l := by omega
  have lk : 8*B2+k < 22*2^l := by omega
  refine ⟨⟨li,lj,lk⟩,?_⟩
  have s0 : 0 < 2^m := by positivity
  generalize hs : 2^m = s at *
  have node (p q r : ℕ) (hp : p<9) (hq : q<9) (hr : r<9) := nodesChk_ok h0.ax.good h1.ax.good h2.ax.good N p q r hp hq hr
  generalize hn : 81*X.i+9*Y.i+Z.i = n at f
  -- the tile
  have cor (p q r : ℕ) (hp : p ≤ 1) (hq : q ≤ 1) (hr : r ≤ 1) :
      ((get 64 w.DM n:ℕ):ℝ)/qr ≤ detR (A0.x.r (X.i+p*s)) (A1.x.r (Y.i+q*s)) (A2.x.r (Z.i+r*s)) := by
    have a1 : p*s ≤ s := by nlinarith
    have a2 : q*s ≤ s := by nlinarith
    have a3 : r*s ≤ s := by nlinarith
    have t := T.DM p q r n hp hq hr (by omega)
    have o := (node (X.i+p*s) (Y.i+q*s) (Z.i+r*s) (by omega) (by omega) (by omega)).dl
    rw [show 81*(X.i+p*s)+9*(Y.i+q*s)+(Z.i+r*s) = n+(81*(p*s)+9*(q*s)+r*s) by omega] at o
    refine le_trans ?_ o
    unfold f34
    rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
    have t' : ((get 64 w.DM n*2^14:ℕ):ℝ) ≤ (get 64 w.Q4 (n+(81*(p*s)+9*(q*s)+r*s)):ℝ) := by exact_mod_cast t
    push_cast at t'
    norm_num at t' ⊢
    linarith only [t']
  have tri : TriAll (tileSeg A0.x X.i s) (tileSeg A1.x Y.i s) (tileSeg A2.x Z.i s) (get 64 w.DM n) := by
    refine triAll X5.seg Y5.seg Z5.seg f.pos fun x y z ex ey ez => ?_
    have pick {A : AxG} {i : ℕ} {x : ℝ} (e : (tileSeg A i s).ends x) : ∃ p, p ≤ 1 ∧ x = A.r (i+p*s) := by
      rcases e with e|e
      · exact ⟨0,by omega,by rw [e];simp [tileSeg]⟩
      · exact ⟨1,by omega,by rw [e];simp [tileSeg]⟩
    obtain ⟨p,hp,rfl⟩ := pick ex
    obtain ⟨q,hq,rfl⟩ := pick ey
    obtain ⟨r,hr,rfl⟩ := pick ez
    exact cor p q r hp hq hr
  have G : ∀ x y z, (tileSeg A0.x X.i s).inside x → (tileSeg A1.x Y.i s).inside y → (tileSeg A2.x Z.i s).inside z →
      Gq gq (dq (co x) (co y) (co z)) := by
    intro x y z hx hy hz
    have t := (tri x y z hx hy hz).1.det
    rw [gram_dq] at t
    exact gram_num (X5.cos x hx) (Y5.cos y hy) (Z5.cos z hz) (Y5.s y hy) (Z5.s z hz) t.le f.g
  have a := inTile h0.ax X1 X2 X4 X3
  have b' := inTile h1.ax Y1 Y2 Y4 Y3
  have c := inTile h2.ax Z1 Z2 Z4 Z3
  -- the corners of the cell
  have idx (p q r : ℕ) (hp : p=i ∨ p=i+1) (hq : q=j ∨ q=j+1) (hr : r=k ∨ r=k+1) :
      81*p+9*q+r = n+(81*(p-X.i)+9*(q-Y.i)+(r-Z.i)) ∧ p-X.i ≤ s ∧ q-Y.i ≤ s ∧ r-Z.i ≤ s ∧ p<9 ∧ q<9 ∧ r<9 := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> omega
  have V0 : Corners i j k fun p q r => fp28 ((digOf g).a0 p q r) + f34 (get 64 w.E0 n) ≤ (angOwn (A1.x.r q) (A2.x.r r)).v (A0.x.r p) := by
    intro p q r hp hq hr
    obtain ⟨e,e1,e2,e3,e4,e5,e6⟩ := idx p q r hp hq hr
    refine (f34_add ?_).trans (node p q r e4 e5 e6).a
    change get 64 g.a0 (81*p+9*q+r)*2^6+_ ≤ _
    rw [e];exact T.a0 _ _ _ n e1 e2 e3 (by omega)
  have V1 : Corners i j k fun p q r => fp28 ((digOf g).a1 p q r) + f34 (get 64 w.E1 n) ≤ (angOwn (A2.x.r r) (A0.x.r p)).v (A1.x.r q) := by
    intro p q r hp hq hr
    obtain ⟨e,e1,e2,e3,e4,e5,e6⟩ := idx p q r hp hq hr
    refine (f34_add ?_).trans (node p q r e4 e5 e6).b
    change get 64 g.a1 (81*p+9*q+r)*2^6+_ ≤ _
    rw [e];exact T.a1 _ _ _ n e1 e2 e3 (by omega)
  have V2 : Corners i j k fun p q r => fp28 ((digOf g).a2 p q r) + f34 (get 64 w.E2 n) ≤ (angOwn (A0.x.r p) (A1.x.r q)).v (A2.x.r r) := by
    intro p q r hp hq hr
    obtain ⟨e,e1,e2,e3,e4,e5,e6⟩ := idx p q r hp hq hr
    refine (f34_add ?_).trans (node p q r e4 e5 e6).c
    change get 64 g.a2 (81*p+9*q+r)*2^6+_ ≤ _
    rw [e];exact T.a2 _ _ _ n e1 e2 e3 (by omega)
  have nd (p q r : ℕ) (hp : p<9) (hq : q<9) (hr : r<9) := node p q r hp hq hr
  -- distances for the largest steps
  have ix : ∀ p, (p=i ∨ p=i+1) → (tileSeg A0.x X.i s).inside (A0.x.r p) := by
    rintro p (rfl|rfl)
    · exact ⟨a.lo,a.up.le.trans a.hi⟩
    · exact ⟨a.lo.trans a.up.le,a.hi⟩
  have iy : ∀ p, (p=j ∨ p=j+1) → (tileSeg A1.x Y.i s).inside (A1.x.r p) := by
    rintro p (rfl|rfl)
    · exact ⟨b'.lo,b'.up.le.trans b'.hi⟩
    · exact ⟨b'.lo.trans b'.up.le,b'.hi⟩
  have iz : ∀ p, (p=k ∨ p=k+1) → (tileSeg A2.x Z.i s).inside (A2.x.r p) := by
    rintro p (rfl|rfl)
    · exact ⟨c.lo,c.up.le.trans c.hi⟩
    · exact ⟨c.lo.trans c.up.le,c.hi⟩
  have DL (p q r : ℕ) (hp : p<9) (hq : q<9) (hr : r<9) := T.Dl (81*p+9*q+r) (by omega)
  have DL' (p q r : ℕ) (hp : p<9) (hq : q<9) (hr : r<9) := T.Dl' (81*p+9*q+r) (by omega)
  constructor
  · intro x hx y hy z hz
    refine sum_cell X5.seg Y5.seg Z5.seg tri a b' c (fun p q r hp hq hr => ?_) hx hy hz
    obtain ⟨-,-,-,-,e4,e5,e6⟩ := idx p q r hp hq hr
    have o := node p q r e4 e5 e6
    have t := T.A (81*p+9*q+r) (by omega)
    refine le_trans ?_ (add_le_add (add_le_add o.a o.b) o.c)
    have := f34_28 t
    unfold f34 at this ⊢
    push_cast at this
    rw [← add_div,← add_div]
    exact this
  · intro x hx y hy z hz
    exact angle_cell X5 Y5 Z5 tri f.pos G a b' c f.f0 V0 hx hy hz
  · intro x hx y hy z hz
    have h := angle_cell (V := fun q r p => fp28 ((digOf g).a1 p q r)) Y5 Z5 X5 tri.turn f.pos (fun y z x hy hz hx => (G x y z hx hy hz).turn) b' c a f.f1
      (fun q r p hq hr hp => V1 p q r hp hq hr) hy hz hx
    rw [lerp3_rot] at h
    exact h
  · intro x hx y hy z hz
    have h := angle_cell (V := fun r p q => fp28 ((digOf g).a2 p q r)) Z5 X5 Y5 tri.turn.turn f.pos (fun z x y hz hx hy => (G x y z hx hy hz).turn.turn) c a b' f.f2
      (fun r p q hr hp hq => V2 p q r hp hq hr) hz hx hy
    rw [lerp3_rot,lerp3_rot] at h
    exact h
  · intro x hx y hy z hz
    refine det_cell X5.seg Y5.seg Z5.seg tri a b' c (fun p q r hp hq hr => ?_) hx hy hz
    obtain ⟨-,-,-,-,e4,e5,e6⟩ := idx p q r hp hq hr
    exact (f34_28 (DL p q r e4 e5 e6)).trans (node p q r e4 e5 e6).dl
  · intro x hx y hy z hz
    refine det_cell_up X5 Y5 Z5 tri f.pos G a b' c f.f3 (fun p q r hp hq hr => ?_) hx hy hz
    obtain ⟨e,e1,e2,e3,e4,e5,e6⟩ := idx p q r hp hq hr
    have t := T.Dh _ _ _ n e1 e2 e3 (by omega)
    rw [← e] at t
    refine le_trans (add_le_add_left (node p q r e4 e5 e6).dh _) ?_
    have t' : ((get 64 w.Q4 (81*p+9*q+r)+1+get 64 w.E3 n:ℕ):ℝ) ≤ ((get 64 g.Dh (81*p+9*q+r)*2^6:ℕ):ℝ) := by exact_mod_cast t
    change f34 _ + f34 _ ≤ fp28 (get 64 g.Dh (81*p+9*q+r))
    unfold f34 fp28
    rw [← add_div,div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast at t' ⊢
    norm_num at t' ⊢
    linarith only [t']
  · intro q r hq hr
    obtain ⟨-,-,-,-,e4,e5,e6⟩ := idx i q r (.inl rfl) hq hr
    obtain ⟨-,-,-,-,e4',-,-⟩ := idx (i+1) q r (.inr rfl) hq hr
    have o := node i q r e4 e5 e6
    have o' := node (i+1) q r e4' e5 e6
    have t := tri _ _ _ (ix i (.inl rfl)) (iy q hq) (iz r hr)
    have t' := tri _ _ _ (ix (i+1) (.inr rfl)) (iy q hq) (iz r hr)
    have cs := h0.ax.cos_step hi li
    exact step_dl (DL i q r e4 e5 e6) (DL' i q r e4 e5 e6) (DL (i+1) q r e4' e5 e6) (DL' (i+1) q r e4' e5 e6) o.dl o.dh o'.dl o'.dh
      (stepT_real f.s0 (X5.cos _ (ix i (.inl rfl))) (X5.cos _ (ix (i+1) (.inr rfl))) (Y5.cos _ (iy q hq)) (Z5.cos _ (iz r hr)) f.pos t.2 t'.2
        (det_sq t.1) (det_sq t'.1) cs.1 cs.2)
  · intro p r hp hr
    obtain ⟨-,-,-,-,e4,e5,e6⟩ := idx p j r hp (.inl rfl) hr
    obtain ⟨-,-,-,-,-,e5',-⟩ := idx p (j+1) r hp (.inr rfl) hr
    have o := node p j r e4 e5 e6
    have o' := node p (j+1) r e4 e5' e6
    have t := tri _ _ _ (ix p hp) (iy j (.inl rfl)) (iz r hr)
    have t' := tri _ _ _ (ix p hp) (iy (j+1) (.inr rfl)) (iz r hr)
    have cs := h1.ax.cos_step hj lj
    exact step_dl (DL p j r e4 e5 e6) (DL' p j r e4 e5 e6) (DL p (j+1) r e4 e5' e6) (DL' p (j+1) r e4 e5' e6) o.dl o.dh o'.dl o'.dh
      (stepT_real f.s1 (Y5.cos _ (iy j (.inl rfl))) (Y5.cos _ (iy (j+1) (.inr rfl))) (Z5.cos _ (iz r hr)) (X5.cos _ (ix p hp)) f.pos t.2 t'.2
        ((det_sq t.1).trans (dq_turn _ _ _)) ((det_sq t'.1).trans (dq_turn _ _ _)) cs.1 cs.2)
  · intro p q hp hq
    obtain ⟨-,-,-,-,e4,e5,e6⟩ := idx p q k hp hq (.inl rfl)
    obtain ⟨-,-,-,-,-,-,e6'⟩ := idx p q (k+1) hp hq (.inr rfl)
    have o := node p q k e4 e5 e6
    have o' := node p q (k+1) e4 e5 e6'
    have t := tri _ _ _ (ix p hp) (iy q hq) (iz k (.inl rfl))
    have t' := tri _ _ _ (ix p hp) (iy q hq) (iz (k+1) (.inr rfl))
    have cs := h2.ax.cos_step hk lk
    exact step_dl (DL p q k e4 e5 e6) (DL' p q k e4 e5 e6) (DL p q (k+1) e4 e5 e6') (DL' p q (k+1) e4 e5 e6') o.dl o.dh o'.dl o'.dh
      (stepT_real f.s2 (Z5.cos _ (iz k (.inl rfl))) (Z5.cos _ (iz (k+1) (.inr rfl))) (X5.cos _ (ix p hp)) (Y5.cos _ (iy q hq)) f.pos t.2 t'.2
        ((det_sq t.1).trans (dq_turn _ _ _).symm) ((det_sq t'.1).trans (dq_turn _ _ _).symm) cs.1 cs.2)

theorem lerp3_turn (p q r : ℝ) (V : ℕ → ℕ → ℕ → ℝ) (i j k : ℕ) :
    lerp3 q r p (fun j k i => V i j k) j k i = lerp3 p q r V i j k := by rw [lerp3_rot]

theorem block_ok (K : Knots d) (h0 : AxisR d l B0 (2^m) A0) (h1 : AxisR d l B1 (2^m) A1) (h2 : AxisR d l B2 (2^m) A2)
    (h : blockChk (22*2^l) m (8*B0) (8*B1) (8*B2) A0 A1 A2 w g ok z = true) : GeoSpec10 d ⟨l,B0,B1,B2⟩ g ok z := by
  unfold blockChk at h
  rw [Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
    Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨c1,c2⟩,c3⟩,c4⟩,c5⟩,c6⟩,c7⟩,c8⟩,c9⟩,c10⟩,c11⟩,c12⟩,c13⟩,c14⟩ := h
  have hm : m < 4 := Nat.blt_eq.mp c4
  have T := tab_ok c1 c2 c3
  obtain ⟨enc,cap⟩ := shape_ok c1
  have hH : P9 w.H 41 (get 64 w.H) := by
    unfold wordChk at c2
    rw [Bool.and_eq_true] at c2
    exact m729_ok (by decide) c2.2
  refine ⟨deadChk_ok h0.ax h1.ax h2.ax hH c11 c12,digOf g,enc,cap,fun i j k hi hj hk b => ?_⟩
  obtain ⟨⟨li,lj,lk⟩,C⟩ := cell_ok h0 h1 h2 hm c14 T c13 hi hj hk b
  refine ⟨li,lj,lk,?_⟩
  simp only [g64_eq] at c5 c6 c7 c8 c9 c10
  dsimp only
  have vx := h0.ax.val hi li
  have vy := h1.ax.val hj lj
  have vz := h2.ax.val hk lk
  have fx := h0.ax.frac hi li
  have fy := h1.ax.frac hj lj
  have fz := h2.ax.frac hk lk
  have kx := h0.ax.kap (by omega)
  have ky := h1.ax.kap (by omega)
  have kz := h2.ax.kap (by omega)
  refine ⟨vx,vy,vz,fun x y z ix iy iz => ?_,fun x y z ix iy iz => ?_,fun x y z ix iy iz => ?_,fun x y z ix iy iz => ?_⟩
  all_goals
    have mx := h0.ax.mem hi li ix
    have my := h1.ax.mem hj lj iy
    have mz := h2.ax.mem hk lk iz
    have rx := vx.inR ix
    have ry := vy.inR iy
    have rz := vz.inR iz
    rw [fx,fy,fz]
  · rw [kx]
    have t1 := tcChk_ok h1.ax c6 hj lj my
    have t2 := tcChk_ok h2.ax c7 hk lk mz
    have pq := pqChk_ok h1.ax h2.ax c8 hj hk lj lk my mz
    refine ⟨ry.pos,rz.pos,by linarith only [ry.lo],by linarith only [rz.lo],t1.1,t2.1,t1.2,t2.2,?_,pq.1,?_,pq.2,C.Dl x mx y my z mz,C.Dh x mx y my z mz,C.E0⟩
    all_goals
      have py := pos_mem (div_lt_div_of_pos_right (by exact_mod_cast (h1.ax.step j hj lj).1) scale_pos : A1.x.r j < A1.x.r (j+1)) my
      have pz := pos_mem (div_lt_div_of_pos_right (by exact_mod_cast (h2.ax.step k hk lk).1) scale_pos : A2.x.r k < A2.x.r (k+1)) mz
      exact lerp_ge py (lerp_ge pz (fp28_nonneg _) (fp28_nonneg _)) (lerp_ge pz (fp28_nonneg _) (fp28_nonneg _))
  · rw [ky]
    have t1 := tcChk_ok h2.ax c7 hk lk mz
    have t2 := tcChk_ok h0.ax c5 hi li mx
    have pq := pqChk_ok h2.ax h0.ax c9 hk hi lk li mz mx
    refine ⟨rz.pos,rx.pos,by linarith only [rz.lo],by linarith only [rx.lo],t1.1,t2.1,t1.2,t2.2,?_,pq.1,?_,pq.2,?_,?_,fun c a hc ha => C.E1 a c ha hc⟩
    · have pz := pos_mem (div_lt_div_of_pos_right (by exact_mod_cast (h2.ax.step k hk lk).1) scale_pos : A2.x.r k < A2.x.r (k+1)) mz
      have px := pos_mem (div_lt_div_of_pos_right (by exact_mod_cast (h0.ax.step i hi li).1) scale_pos : A0.x.r i < A0.x.r (i+1)) mx
      exact lerp_ge pz (lerp_ge px (fp28_nonneg _) (fp28_nonneg _)) (lerp_ge px (fp28_nonneg _) (fp28_nonneg _))
    · have pz := pos_mem (div_lt_div_of_pos_right (by exact_mod_cast (h2.ax.step k hk lk).1) scale_pos : A2.x.r k < A2.x.r (k+1)) mz
      have px := pos_mem (div_lt_div_of_pos_right (by exact_mod_cast (h0.ax.step i hi li).1) scale_pos : A0.x.r i < A0.x.r (i+1)) mx
      exact lerp_ge pz (lerp_ge px (fp28_nonneg _) (fp28_nonneg _)) (lerp_ge px (fp28_nonneg _) (fp28_nonneg _))
    · rw [← det_turn]
      exact (lerp3_turn _ _ _ (fun i j k => fp28 ((digOf g).Dl i j k)) i j k).trans_le (C.Dl x mx y my z mz)
    · rw [← det_turn]
      exact (C.Dh x mx y my z mz).trans_eq (lerp3_turn _ _ _ (fun i j k => fp28 ((digOf g).Dh i j k)) i j k).symm
  · rw [kz]
    have t1 := tcChk_ok h0.ax c5 hi li mx
    have t2 := tcChk_ok h1.ax c6 hj lj my
    have pq := pqChk_ok h0.ax h1.ax c10 hi hj li lj mx my
    have px := pos_mem (div_lt_div_of_pos_right (by exact_mod_cast (h0.ax.step i hi li).1) scale_pos : A0.x.r i < A0.x.r (i+1)) mx
    have py := pos_mem (div_lt_div_of_pos_right (by exact_mod_cast (h1.ax.step j hj lj).1) scale_pos : A1.x.r j < A1.x.r (j+1)) my
    refine ⟨rx.pos,ry.pos,by linarith only [rx.lo],by linarith only [ry.lo],t1.1,t2.1,t1.2,t2.2,?_,pq.1,?_,pq.2,?_,?_,C.E2⟩
    · exact lerp_ge px (lerp_ge py (fp28_nonneg _) (fp28_nonneg _)) (lerp_ge py (fp28_nonneg _) (fp28_nonneg _))
    · exact lerp_ge px (lerp_ge py (fp28_nonneg _) (fp28_nonneg _)) (lerp_ge py (fp28_nonneg _) (fp28_nonneg _))
    · rw [det_turn]
      exact (lerp3_rot _ _ _ (fun i j k => fp28 ((digOf g).Dl i j k)) i j k).symm.trans_le (C.Dl x mx y my z mz)
    · rw [det_turn]
      exact (C.Dh x mx y my z mz).trans_eq (lerp3_rot _ _ _ (fun i j k => fp28 ((digOf g).Dh i j k)) i j k)
  · exact ⟨C.A x mx y my z mz,C.a0 x mx y my z mz,C.a1 x mx y my z mz,C.a2 x mx y my z mz⟩

/-- the word for beta of the same block -/
theorem block_beta (h0 : AxisR d l B0 (2^m) A0) (h1 : AxisR d l B1 (2^m) A1) (h2 : AxisR d l B2 (2^m) A2)
    (h : blockChk (22*2^l) m (8*B0) (8*B1) (8*B2) A0 A1 A2 w g ok z = true) {e pen n : ℕ}
    (b : betaChk (22*2^l) (8*B0) (8*B1) (8*B2) A0.wm A1.wm A2.wm w.H ok e pen = true) : extra10 d ⟨l,B0,B1,B2⟩ ok n e := by
  unfold blockChk at h
  rw [Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
    Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨c1,c2⟩,c3⟩,c4⟩,c5⟩,c6⟩,c7⟩,c8⟩,c9⟩,c10⟩,c11⟩,c12⟩,c13⟩,c14⟩ := h
  have hH : P9 w.H 41 (get 64 w.H) := by
    unfold wordChk at c2
    rw [Bool.and_eq_true] at c2
    exact m729_ok (by decide) c2.2
  exact .inr (betaChk_ok h0.ax h1.ax h2.ax hH c11 b)

end
end T31.Node
