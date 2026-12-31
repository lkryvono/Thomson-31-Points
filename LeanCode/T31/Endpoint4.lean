module
public import T31.Cleared4

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane
open Cert CaseGeometry
noncomputable section

def RoutedPrices (p : TP) (h : ℕ) (f g : Cube) :=
  ∀ k, k<8 → ∀ r, atN (get 168 p.values r) 40 0 = selectKey h k →
     cornerOf f k ≤ priceWord (get 168 p.values r) ∧
     cornerOf g k ≤ supportWord (get 168 p.values r)

theorem tri_const (x : ℕ → ℝ) (r u v w : ℝ) :
    tri (fun k => r + x k) u v w = r + tri x u v w := by unfold tri bil mixR; ring

theorem earned_lower {p : TP} {j h : ℕ} {u v w : ℝ} {f g : Cube}
    (insideU : inside u) (insideV : inside v) (insideW : inside w)
    (slack : 0 ≤ g u v w)
    (sl : Lines f u v w (curveFee p j 0) (curveFee p j 1) (curveFee p j 2) (curveFee p j 3))
    (gl : Lines g u v w 0 0 0 (allow p j))
    (prices : RoutedPrices p h f g)
    (ok : Earned p j h) : f u v w ≤ p.goal := by
  rcases ok with ⟨X,Y,x,o,l⟩|⟨β,pos,X,Y,x,o,l⟩
  · have eq (k : ℕ) (hk : k<8) : ((off:ℝ)+allow p j)+cornerOf g k ≤ X k := by
      obtain ⟨r,key,t⟩ := x _ hk
      simp only [if_true] at t
      linarith only [t,(prices _ hk r key).2]
    have b := tri_mono insideU insideV insideW
      (x:=fun k => ((off:ℝ)+allow p j)+cornerOf g k) eq
    rw [tri_const] at b
    have d := oct_bound le_rfl le_rfl le_rfl insideU insideV insideW o
    have z := tri_est insideU insideV insideW gl
    simp only [loss,zero_mul,zero_add,add_zero] at d z
    exfalso
    linarith only [l,b,d,z,slack]
  refine paid_support insideU insideV insideW (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    sl gl slack pos ?_ o l
  intro k hk
  obtain ⟨r,key,t⟩ := x _ hk
  obtain ⟨lc,gc⟩ := prices _ hk r key
  simp only [Bool.false_eq_true,if_false] at t
  linarith only [t,lc,mul_le_mul_of_nonneg_left gc pos]

structure LocalFace (p : TP) (j h : ℕ) (cost : ℝ) : Prop where
  valid : skip p j = false
  upper : ∃ u v w : ℝ, inside u ∧ inside v ∧ inside w ∧
    ∃ f g : Cube, f u v w = (off:ℝ) - scale * cost ∧ 0 ≤ g u v w ∧
      Lines f u v w (curveFee p j 0) (curveFee p j 1) (curveFee p j 2) (curveFee p j 3) ∧
      Lines g u v w 0 0 0 (allow p j) ∧ RoutedPrices p h f g

theorem LocalFace.lower {p : TP} {j a b c : ℕ} {cost : ℝ}
    (t : LocalFace p j (rect a b c) cost) (s : Finished p j a b c) :
    ((off:ℝ)-p.goal)/scale ≤ cost := by
  have e := s.2.resolve_left (by rw [t.valid];decide)
  obtain ⟨u,v,w,pu,pv,pw,f,g,k,z,r,l,n⟩ := t.upper
  have y := earned_lower pu pv pw z r l n e
  rw [k] at y
  exact (div_le_iff₀ scale_pos).mpr (by linarith only [y])

def FaceTests (q : B4.Pack) (Y : Config) :=
  ∀ (s : Span Y q.r.d), B4.start q = true → Box Y q.r.d →
    ∀ i, i<58 → ∀ f x, q.r.faces[i]? = some f → q.pages[i]? = some x →
      B4.part q i f x = true → ∀ j a b c, j<f.cp.nl → keyed f.tp j (rect a b c) →
        InRange (meshVal q.r.t) (xyz q Y i 0) a → InRange (meshVal q.r.t) (xyz q Y i 1) b →
        InRange (meshVal q.r.t) (xyz q Y i 2) c → LocalFace f.tp j (rect a b c) (T31.One.price (q:=q) s i)

theorem cell_rule {q : B4.Pack} {Y : Config} (ok : B4.check q = true) (h : FaceTests q Y) :
    CellRule q Y := by
  intro s st box i hi f x hf hx p _
  obtain ⟨j,a,b,c,k,v,r,u,t⟩ := hit4_box (start_top ok) box hi p
  exact (h s st box i hi f x hf hx p j a b c k v.1 r u t).lower v
end
end T31.One.Lane
