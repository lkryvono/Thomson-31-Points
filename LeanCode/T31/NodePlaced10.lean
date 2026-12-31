module
public import T31.NodeLayout10
@[expose] public section
namespace T31.Node
open T31.One Lane Lane.Form Cert T31.Face
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def fp28 (a : ℕ) : ℝ := (a:ℝ)/2^28
def fp56 (a : ℕ) : ℝ := (a:ℝ)/2^56

def Words10.part (b : Words10) (σ κ : ℝ) : BasePart10 :=
  ⟨fp56 ∘ b.sc, fp28 ∘ b.U,fp28 ∘ b.V,fp28 ∘ b.Z,fp28 ∘ b.wu,fp28 ∘ b.wr,σ,κ⟩

def Words10.oriented (b : Words10) (x : Node10.Side) (c d : ℕ) (σ κ : ℝ) : Side10 :=
  ⟨fp56 ∘ b.sc,fp28 ∘ get (64*c) x.U,fp28 ∘ get (64*d) x.V,fp28 ∘ zWord x,
    fp28 ∘ b.wu,fp28 ∘ b.wr,fp28 x.uu,fp28 x.uv,fp28 x.uz,fp28 x.zx,σ,κ⟩

variable {b : Words10} {x : Node10.Side} {a c d e i : ℕ} {σ κ r p : ℝ} {F : Fees ℝ}

theorem fp28_nn (x : ℕ) : 0 ≤ fp28 x := by unfold fp28; positivity

theorem mean_nonneg (f : ℕ → ℕ) (i : ℕ) (hp : p ∈ I01) : 0 ≤ mean1 p (fp28 ∘ f) i :=
  lerp_ge hp (fp28_nn _) (fp28_nn _)

theorem shift_bound {f g : ℕ → ℕ} {u k : ℕ} (a : u ≤ k) (b : ∀ i, i<9 → f i + (k-u) = g i)
    (hi : i<8) (p : ℝ) :
    mean1 p (fp28 ∘ f) i + fp28 k = mean1 p (fp28 ∘ g) i + fp28 u := by
  simp only [mean1,lerp,Function.comp_apply,fp28,← b i (by omega),← b (i+1) (by omega),
    Nat.cast_add,Nat.cast_sub a]
  ring

theorem placed10 (h : Placed10 b x a c d e)
    (v : (b.part σ κ).Valid F i p r) (hi : i<8) (hp : p ∈ I01)
    (w : 0 ≤ 2*F.halfW) (k : κ ≤ r^2) :
    (b.oriented x c d σ κ).Valid F i p r := by
  have E : fp28 536870912 = 2 := by norm_num [fp28]
  have L : fp28 268435456 = 1 := by norm_num [fp28]
  have U := shift_bound h.z.uu h.ucast hi p
  have V := shift_bound h.z.uv h.vcast hi p
  have Z := shift_bound h.z.uz h.z.val hi p
  rw [E] at U V
  rw [L] at Z
  obtain ⟨s,u,v,z,W,R⟩ := v
  dsimp only [Words10.part] at s u v z W R
  refine ⟨s,mean_nonneg _ _ hp,?_,mean_nonneg _ _ hp,?_,mean_nonneg _ _ hp,?_,
    w,W,mul_nonneg w (sub_nonneg.mpr k),R,fp28_nn _,fp28_nn _,fp28_nn _,?_⟩
  · dsimp only [Words10.oriented]; linarith only [U,u]
  · dsimp only [Words10.oriented]; linarith only [V,v]
  · dsimp only [Words10.oriented]; linarith only [Z,z]
  have l := Nat.cast_le (α:=ℝ) |>.mpr (h.z.up i hi)
  have m := Nat.cast_le (α:=ℝ) |>.mpr (h.z.dn i hi)
  rw [Nat.cast_add] at l m
  rw [abs_le]
  simp only [Words10.oriented,Function.comp_apply,fp28]
  constructor <;> linarith only [l,m]

end
end T31.Node
