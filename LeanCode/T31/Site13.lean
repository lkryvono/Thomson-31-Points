module
public import T31.Cuboid16

@[expose] public section
namespace T31.Face.P13
open Jet Chord
noncomputable section

/-- At most one extra slope, with any of the three positions allowed. -/
structure Shift (i j k : Branch) (w d t : ℝ) : Prop where
  mid : 0 ≤ w
  dev : 0 ≤ d
  extra : 0 ≤ t
  cost : ∃ a b c, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a+b+c ≤ t ∧
    |i.w-w| ≤ d+a ∧ |j.w-w| ≤ d+b ∧ |k.w-w| ≤ d+c

variable {i j k : Branch} {w d t r x y : ℝ}
theorem Shift.rot (h : Shift i j k w d t) : Shift j k i w d t := by
  obtain ⟨m,e,l,a,b,c,A,B,C,z,p,q,u⟩ := h
  exact ⟨m,e,l,b,c,a,B,C,A,by linarith only [z],q,u,p⟩

theorem Shift.total (h : Shift i j k w d t) {q u v p a b : ℝ}
    (hs : q+u+v ≤ p) (ha : |q|+(|u|+|v|) ≤ a) (hb : max |q| (max |u| |v|) ≤ b) :
    i.w*q+j.w*u+k.w*v ≤ w*p + (d*a + t*b) := by
  obtain ⟨m,e,l,g,r,s,A,B,C,z,x,y,f⟩ := h
  simp only [max_le_iff] at hb
  have b0 := (abs_nonneg _).trans hb.1
  linarith only [perturb x q,perturb y u,perturb f v,mul_le_mul_of_nonneg_left hs m,
    mul_le_mul_of_nonneg_left ha e,mul_le_mul_of_nonneg_left hb.1 A,
    mul_le_mul_of_nonneg_left hb.2.1 B,mul_le_mul_of_nonneg_left hb.2.2 C,
    mul_le_mul_of_nonneg_right z b0]

theorem Shift.angular (h : Shift i j k w d t) (pr : 0<r) (hz : (Jet.dot.v r)^2 < 1)
    (g : 0 < Δ (Jet.dot.v r) x y) {p a b : ℝ} (hs : qs r x y ≤ p)
    (ha : |qi r x y| + (|qj r x y| + |qj r y x|) ≤ a)
    (hb : max |qi r x y| (max |qj r x y| |qj r y x|) ≤ b) :
    (Branch.angular i j k x y).dd r ≤ (w*p + (d*a+t*b))/Den r x y := by
  rw [angular_dd i j k pr.ne' hz g]
  exact div_le_div_of_nonneg_right (h.total hs ha hb) (Real.sqrt_nonneg _)

/- Curvature and the correction can differ at every tip, provided each
curvature estimate holds over the *whole* interpolation cell. -/
variable {X Y Z : Interval}
structure Local (i j k : Branch) (X Y Z : Interval) (L : ℝ) : Prop where
  cert : ∃ A B C : ℝ, Branch.Pure i j k X Y Z A ∧ Branch.Pure j k i Y Z X B ∧
    Branch.Pure k i j Z X Y C ∧ X.err A + Y.err B + Z.err C ≤ L

theorem local_lower {m u v : ℝ} (hr : r ∈ X.pts) (hu : u ∈ Y.pts) (hv : v ∈ Z.pts)
    (tips : ∀ a, X.tip a → ∀ b, Y.tip b → ∀ c, Z.tip c →
      ∃ L, Local i j k X Y Z L ∧ m + L ≤ Branch.value i j k a b c) :
    m ≤ Branch.value i j k r u v := by
  let endOf := fun (I : Interval) (b : Bool) => if b then I.b else I.a
  have pick : ∀ (I : Interval) (b : Bool), I.tip (endOf I b) := by
    intro I b
    cases b
    · exact Or.inl rfl
    · exact Or.inr rfl
  have get : ∀ (I : Interval) {x : ℝ}, I.tip x → ∃ b, endOf I b = x := by
    intro I x h
    rcases h with rfl|rfl
    · exact ⟨false,rfl⟩
    · exact ⟨true,rfl⟩
  let f := fun (p : Bool × Bool × Bool) => Branch.value i j k (endOf X p.1) (endOf Y p.2.1) (endOf Z p.2.2)
  obtain ⟨p,_,le⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  have small : ∀ a, X.tip a → ∀ b, Y.tip b → ∀ c, Z.tip c → f p ≤ Branch.value i j k a b c := by
    intro a ha b hb c hc
    obtain ⟨x,rfl⟩ := get X ha
    obtain ⟨y,rfl⟩ := get Y hb
    obtain ⟨z,rfl⟩ := get Z hc
    exact le (x,y,z) (Finset.mem_univ _)
  obtain ⟨L,h,t⟩ := tips _ (pick X p.1) _ (pick Y p.2.1) _ (pick Z p.2.2)
  obtain ⟨A,B,C,l,q,s,d⟩ := h.cert
  change m + L ≤ f p at t
  apply le_trans _ (Branch.cell_lower hr hu hv l q s small)
  linarith only [d,t]
end
end T31.Face.P13
