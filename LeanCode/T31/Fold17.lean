module
public import T31.Certificates.Raw.Raw16
public import T31.Hull13

@[expose] public section
set_option maxRecDepth 8192
namespace T31.FP
open CaseGeometry Face P16 Finset Rims Lanes
noncomputable section

def V : ℝ := 385.530838064
def πup : ℤ := 31415926536
structure Fold where
  p : Price
  W : Wt
  T : P16.Tr
  raw : Table
  add : ℤ
  Q : ℕ → ℤ

namespace Fold
variable (f : Fold)
structure Valid : Prop where
  price : f.p.Valid
  baseline : 58*(f.add:ℝ) ≤ S*(f.p.base-V)
  angles : ∀ i<6, 0 ≤ f.W i ∧ 10000000000*f.Q i ≤ -2*πup*f.W i
  transfer : ∀ i<6, ∀ j<6, ∀ r, f.T (j+5-i) r = -f.T (i+5-j) r
  faces : ∀ i j k, i<36 → j<36 → k<36 → foldValid f.p f.W f.T i j k (f.raw i j k)

theorem FamilyValid (a : Lanes.Family) {p : Price} {w : Wt} {t : P16.Tr} {add : ℤ} {Q : ℕ → ℤ}
    (pr : p.Valid) (bl : 58*(add:ℝ) ≤ S*(p.base-V))
    (ang : ∀ i<6, 0 ≤ w i ∧ 10000000000*Q i ≤ -2*πup*w i)
    (tr : ∀ i<6, ∀ j<6, ∀ r, t (j+5-i) r = -t (i+5-j) r)
    (inputs : a.inputs (folded p w t) true) (check : a.check true = true) :
    (Fold.mk p w t (prices true a.T) add Q).Valid :=
  ⟨pr,bl,ang,tr,a.fold_ok inputs check⟩

theorem upper_pi : 10000000000*Real.pi ≤ (πup:ℝ) := by
  norm_num [πup]
  linarith only [Real.pi_lt_d20]

variable {f}
theorem Q_bound (h : f.Valid) {i : ℕ} (a : i<6) :
    (f.Q i:ℝ)+(f.W i:ℝ)*(2*Real.pi) ≤ 0 := by
  obtain ⟨l,r⟩ := h.angles i a
  have t : 10000000000*(f.Q i:ℝ) ≤ -2*(πup:ℝ)*f.W i := by exact_mod_cast r
  have b : 0 ≤ (f.W i:ℝ) := by exact_mod_cast l
  linarith only [t,mul_le_mul_of_nonneg_right upper_pi b]

variable {Y : Config} (A : Faceted Y) (f : Fold) (L : Label → ℕ)
def opposite (i j k : Label) := 6*L i + L (A.atlas.turn j k)
def flux (i j : Label) :=
  f.T (L (A.atlas.turn i j)+5-L (A.atlas.turn j i)) (chord Y i j)
def incline (i j : Label) := (f.W (L i):ℝ)*Words.tilt A i j
def value (i j k : Label) := f.raw (opposite A L i j k) (opposite A L j k i) (opposite A L k i j) + f.add

variable {A f L} {i j k : Label}
theorem code_lt (l : ∀ i, L i<6) : opposite A L i j k < 36 := by
  unfold opposite; have := l i;have := l (A.atlas.turn j k);omega

theorem at_side (g : Ready31 A) (f : Fold) (l : ∀ i, L i<6) (t : A.atlas.Tri j i k) :
    foldSide f.p f.W f.T (opposite A L i j k) (chord Y j k) (chord Y k i) (chord Y i j) =
    S*f.p.part (chord Y j k) (chord Y k i) (chord Y i j) + f.incline A L i j + f.flux A L j k := by
  have h := l (A.atlas.turn j k)
  have e := Labels.ang_at g.geo.admiss i j k
  unfold Labels.ang at e
  unfold foldSide opposite incline Words.tilt flux
  rw [show (6*L i+L (A.atlas.turn j k))/6=L i by omega,
      show (6*L i+L (A.atlas.turn j k))%6=L (A.atlas.turn j k) by omega,e,t.a.next,t.rot.rot.a.next]
end Fold
end
end T31.FP
