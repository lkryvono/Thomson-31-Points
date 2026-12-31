module
public import T31.Oct4

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One
open Cert Lane
noncomputable section

def Cube := ℝ → ℝ → ℝ → ℝ

def cornerOf (f : Cube) (i : ℕ) :=
  f ((i%2:ℕ):ℝ) ((i/2%2:ℕ):ℝ) ((i/4%2:ℕ):ℝ)

def along (f : ℝ → ℝ) (t a j : ℝ) :=
  f t ≤ mixR t (f 0) (f 1) + a*t*(1-t) + j

structure Lines (f : Cube) (u v w a b c j : ℝ) : Prop where
  has : ∃ d e g : ℝ, d+e+g ≤ j ∧
    (∀ y z : ℝ, inside y → inside z → along (fun x => f x y z) u a d) ∧
    (∀ x z : ℝ, inside x → inside z → along (fun y => f x y z) v b e) ∧
    (∀ x y : ℝ, inside x → inside y → along (fun z => f x y z) w c g)

variable {u v w a b c j : ℝ} {f : Cube}
theorem in0 : inside 0 := ⟨le_rfl,zero_le_one⟩
theorem in1 : inside 1 := ⟨zero_le_one,le_rfl⟩

theorem mix_mono {x y x' y' : ℝ} (h : inside u) (l : x ≤ x') (r : y ≤ y') :
    mixR u x y ≤ mixR u x' y' :=
  add_le_add (mul_le_mul_of_nonneg_left l (sub_nonneg.mpr h.2)) (mul_le_mul_of_nonneg_left r h.1)

theorem tri_mono {x y : ℕ → ℝ} (hu : inside u) (hv : inside v) (hw : inside w)
    (h : ∀ i, i<8 → x i ≤ y i) : tri x u v w ≤ tri y u v w := by
  apply mix_mono hw <;> apply mix_mono hv <;> apply mix_mono hu <;> apply h <;> decide

theorem tri_linear (x y : ℕ → ℝ) (p r : ℝ) (u v w : ℝ) :
    tri (fun i => x i+p*y i+r) u v w = tri x u v w + p*tri y u v w + r := by
  unfold tri bil mixR
  ring

theorem tri_est (hu : inside u) (hv : inside v) (hw : inside w)
    (s : Lines f u v w a b c j) :
    f u v w ≤ tri (cornerOf f) u v w + loss a b c u v w + j := by
  obtain ⟨d,e,g,cost,X,Y,Z⟩ := s.has
  unfold along at X Y Z
  have B (z) (hz : inside z) := mix_mono hv (X 0 z in0 hz) (X 1 z in1 hz)
  have P (z) (hz : inside z) := (Y u z hu hz).trans (add_le_add_left (add_le_add_left (B z hz) _) _)
  have F := mix_mono hw (P 0 in0) (P 1 in1)
  apply le_trans ((Z u v hu hv).trans (add_le_add_left (add_le_add_left F _) _))
  norm_num [tri,bil,cornerOf,mixR,loss]
  linarith only [cost]

theorem paid_oct {x y : ℕ → ℝ} {target : ℝ}
    (hu : inside u) (hv : inside v) (hw : inside w)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (s : Lines f u v w a b c j)
    (p : ∀ i, i<8 → cornerOf f i ≤ x i)
    (o : Oct a b c x y) (ok : y 6 + j ≤ target) :
    f u v w ≤ target := by
  have l := tri_mono hu hv hw p
  have t := oct_bound ha hb hc hu hv hw o
  linarith only [tri_est hu hv hw s,l,t,ok]

theorem paid_support {x y : ℕ → ℝ} {target β allow : ℝ} {g : Cube}
    (hu : inside u) (hv : inside v) (hw : inside w)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (s : Lines f u v w a b c j) (sg : Lines g u v w 0 0 0 allow)
    (pos : 0 ≤ g u v w) (beta : 0 ≤ β)
    (p : ∀ i, i<8 → cornerOf f i + β * cornerOf g i + β * allow ≤ x i)
    (o : Oct a b c x y) (ok : y 6 + j ≤ target) :
    f u v w ≤ target := by
  have l := tri_mono hu hv hw (x:=fun i => cornerOf f i + β*cornerOf g i + β*allow) p
  rw [tri_linear] at l
  have t := oct_bound ha hb hc hu hv hw o
  have r := tri_est hu hv hw sg
  simp only [loss,zero_mul,add_zero] at r
  linarith only [tri_est hu hv hw s,l,t,ok,mul_le_mul_of_nonneg_left (pos.trans r) beta]
end
end T31.One
