module
public import T31.NodeAnalysis9
@[expose] public section
namespace CellHeight
-- x,y,z are squared chords. C = 1 - (845/1000)^2.
local notation "C" => (285975/1000000 : ℝ)
def possible (x y z : ℝ) : Prop :=
  0 ≤ C*(2*(x*y+y*z+z*x)-x^2-y^2-z^2)-x*y*z
def OK (x : ℝ) := 269/1000 ≤ x ∧ x ≤ 11285/10000
def span (a b : ℝ) := OK a ∧ OK b ∧ b-a ≤ 169/1000

theorem turn {x y z : ℝ} (h : possible x y z) : possible y z x := by
  unfold possible at *
  linarith

theorem floor1 {x : ℝ} (a : OK x) : 17/1000 ≤ x*(4*C-x) := by
  nlinarith [mul_nonneg (sub_nonneg.mpr a.1) (sub_nonneg.mpr a.2)]
theorem floor2 {x : ℝ} (a : OK x) (h : x ≤ 99/100) : 15/100 ≤ x*(4*C-x) := by
  nlinarith [mul_nonneg (sub_nonneg.mpr a.1) (sub_nonneg.mpr h)]
theorem discriminant {x y z : ℝ} (p : OK x) (q : OK y) (r : OK z)
    (h : 2*C*x ≤ 2*C*(y+z) - y*z) :
    255/100000 ≤ y*(4*C-y)*(z*(4*C-z)) := by
  by_cases a : y ≤ 99/100
  · nlinarith only [mul_le_mul (floor2 q a) (floor1 r) (by norm_num) (by linarith [floor2 q a])]
  by_cases b : z ≤ 99/100
  · nlinarith only [mul_le_mul (floor1 q) (floor2 r b) (by norm_num) (by linarith [floor1 q])]
  nlinarith [p.1,mul_nonneg (sub_nonneg.mpr (le_of_not_ge a)) (sub_nonneg.mpr (le_of_not_ge b))]

theorem endpoint {a b x y z : ℝ} (s : span a b) (q : OK y) (r : OK z)
    (ha : a ≤ x) (hb : x ≤ b) (p : possible x y z) : possible a y z ∨ possible b y z := by
  by_contra! h
  let d := 2*C*(y+z)-y*z
  have cmp (t : ℝ) (bad : ¬ possible t y z) :
      0 < (x-t)*(d-C*(x+t)) := by
    unfold possible at bad p
    dsimp [d]
    linarith
  have lo : 2*C*a ≤ d := by
    have u := pos_of_mul_pos_right (cmp a h.1) (sub_nonneg.mpr ha)
    linarith
  have hi : d ≤ 2*C*b := by
    have v := cmp b h.2
    have u : d-C*(x+b) < 0 := by
      by_contra! j
      exact (not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hb) j)) v
    linarith
  have Δ := discriminant s.1 q r lo
  have wide (t : ℝ) (bad : ¬ possible t y z) : 255/100000 < (2*C*t-d)^2 := by
    unfold possible at bad
    dsimp [d]
    linarith
  rcases le_total d (C*(a+b)) with L|L
  · nlinarith only [wide a h.1, sq_le_sq' (show -(C*(169/1000)) ≤ 2*C*a-d by linarith [s.2.2])
      (show 2*C*a-d ≤ C*(169/1000) by linarith)]
  · nlinarith only [wide b h.2, sq_le_sq' (show -(C*(169/1000)) ≤ 2*C*b-d by linarith)
      (show 2*C*b-d ≤ C*(169/1000) by linarith [s.2.2])]

theorem pick {a b x y z : ℝ} (s : span a b) (q : OK y) (r : OK z)
    (h : a ≤ x ∧ x ≤ b) (p : possible x y z) :
    ∃ t, (t = a ∨ t = b) ∧ OK t ∧ possible y z t := by
  rcases endpoint s q r h.1 h.2 p with v|v
  · exact ⟨a,.inl rfl,s.1,turn v⟩
  · exact ⟨b,.inr rfl,s.2.1,turn v⟩

theorem corner {a b c d e f x y z : ℝ} (A : span a b) (B : span c d) (D : span e f)
    (X : a ≤ x ∧ x ≤ b) (Y : c ≤ y ∧ y ≤ d) (Z : e ≤ z ∧ z ≤ f) (p : possible x y z) :
    ∃ u v w, (u = a ∨ u = b) ∧ (v = c ∨ v = d) ∧ (w = e ∨ w = f) ∧ possible u v w := by
  have yy : OK y := ⟨B.1.1.trans Y.1,Y.2.trans B.2.1.2⟩
  have zz : OK z := ⟨D.1.1.trans Z.1,Z.2.trans D.2.1.2⟩
  obtain ⟨u,i,o,t⟩ := pick A yy zz X p
  obtain ⟨v,j,l,k⟩ := pick B zz o Y t
  obtain ⟨w,m,_,n⟩ := pick D o l Z k
  exact ⟨u,v,w,i,j,m,n⟩
end CellHeight

namespace T31.Node
open T31.Face
noncomputable section

def Segment.Thin (I : Segment) := I.Valid ∧ I.hi^2 - I.lo^2 ≤ 169/1000
def Dead (X Y Z : Segment) : Prop :=
  (0.850 < X.lo ∧ 0.850 < Y.lo ∧ 0.850 < Z.lo) ∨
  (X.Thin ∧ Y.Thin ∧ Z.Thin ∧
   ∀ x y z, X.ends x → Y.ends y → Z.ends z → H x y z < 0)

def CellSafe (X Y Z : Segment) (F : Surface) (T : ℝ) :=
  ∀ x y z, X.inside x → Y.inside y → Z.inside z → P16.Domain x y z → T ≤ F x y z

theorem sqOK {r : ℝ} (l : 519/1000 ≤ r) (h : r ≤ 10623/10000) : CellHeight.OK (r^2) := by
  constructor <;> nlinarith

theorem Segment.sqSpan {I : Segment} (h : I.Thin) : CellHeight.span (I.lo^2) (I.hi^2) :=
  ⟨sqOK h.1.1 (h.1.2.1.le.trans h.1.2.2),sqOK (h.1.1.trans h.1.2.1.le) h.1.2.2,h.2⟩

theorem Segment.pow {I : Segment} {r : ℝ} (p : I.Thin) (h : I.inside r) :
    I.lo ^ 2 ≤ r ^ 2 ∧ r ^ 2 ≤ I.hi ^ 2 := by
  constructor <;> nlinarith [p.1.1,h.1,h.2]

theorem Segment.end_pow {I : Segment} {r : ℝ} (h : r=I.lo^2 ∨ r=I.hi^2) :
    ∃ t, I.ends t ∧ t^2=r := h.elim (fun a => ⟨_,Or.inl rfl,a.symm⟩)
      (fun a => ⟨_,Or.inr rfl,a.symm⟩)

theorem dead_safe (hs : SupportOK) {X Y Z : Segment} (s : Dead X Y Z) (F : Surface) (T : ℝ) :
    CellSafe X Y Z F T := by
  intro x y z hx hy hz dom
  exfalso
  rcases s with ⟨a,b,c⟩|⟨a,b,c,k⟩
  · rcases dom.2.2.2.1 with h|h|h
    · exact (a.trans_le hx.1).not_ge h
    · exact (b.trans_le hy.1).not_ge h
    exact (c.trans_le hz.1).not_ge h
  have p : CellHeight.possible (x^2) (y^2) (z^2) := hs x y z dom
  obtain ⟨u,v,w,i,j,l,e⟩ := CellHeight.corner (Segment.sqSpan a) (Segment.sqSpan b) (Segment.sqSpan c)
    (Segment.pow a hx) (Segment.pow b hy) (Segment.pow c hz) p
  obtain ⟨r,R,rfl⟩ := Segment.end_pow (I:=X) i
  obtain ⟨s,S,rfl⟩ := Segment.end_pow (I:=Y) j
  obtain ⟨t,P,rfl⟩ := Segment.end_pow (I:=Z) l
  exact (k r s t R S P).not_ge e

structure Charge (X Y Z : Segment) (F : Surface) (u v w : ℝ) : Prop where
  valid : X.Valid ∧ Y.Valid ∧ Z.Valid
  paid : ∃ a b c, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ Curves X Y Z F a b c ∧
    X.fee a ≤ u ∧ Y.fee b ≤ v ∧ Z.fee c ≤ w

def CoversFee (X Y Z : Segment) (F : Surface) (T u v w β : ℝ) : Prop :=
  ∀ x y z, X.ends x → Y.ends y → Z.ends z →
    T + u + v + w + β*(H x y z + X.pen + Y.pen + Z.pen) ≤ F x y z

theorem Charge.lift (hs : SupportOK) (h : Lifted) {X Y Z : Segment} {F : Surface}
    {T u v w β : ℝ} (p : Charge X Y Z F u v w) (b : 0 ≤ β) (q : CoversFee X Y Z F T u v w β) :
    CellSafe X Y Z F T := by
  obtain ⟨a,d,e,ha,hd,he,hc,U,V,W⟩ := p.paid
  intro x y z hx hy hz dom
  apply h X Y Z F a d e β T p.valid.1 p.valid.2.1 p.valid.2.2 ha hd he b hc _ x y z hx hy hz (hs x y z dom)
  intro x' y' z' i j k
  exact le_trans (add_le_add_left (add_le_add (add_le_add (add_le_add_right U _) V) W) _) (q _ _ _ i j k)

end
end T31.Node
