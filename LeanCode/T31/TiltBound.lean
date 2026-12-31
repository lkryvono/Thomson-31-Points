module
public import T31.TiltCost
@[expose] public section
noncomputable section
namespace T31.Lanes.Tilt
open Speed Face G16.Red
set_option maxRecDepth 8192
def bs (B a b : ℕ) := (∀ j<3, terms a b j < 2^50) ∧ penalty B b < 2^59 ∧
  Fix.total (terms a b 0) (terms a b 1) (terms a b 2) ≤ penalty B b
theorem bs_ok {t : G16.Lanes.Tile} {a b : ℕ} (h : G16.Red.bound t a b = true) : bs t.B a b := by
  simp only [G16.Red.bound,G16.every_eq,Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq] at h
  exact ⟨fun j hj => Nat.blt_eq.mp (all_true h.1.1 j hj),h.1.2,h.2⟩

def axes (i j k : Branch) (X Y Z : Interval) (m e : ℝ) (a b : ℕ) :=
  ∃ A B C, P16.Axis i j k X Y Z m e A ∧ P16.Axis j k i Y Z X m e B ∧
    P16.Axis k i j Z X Y m e C ∧ X.err A * 8 * P16.S ≤ terms a b 0 ∧
    Y.err B * 8 * P16.S ≤ terms a b 1 ∧ Z.err C * 8 * P16.S ≤ terms a b 2

def test (s : Fix.Slab) (a b : ℕ) :=
  ((s.G.ok && roots s.G.i s.d s.u && Nat.blt 0 s.d) &&
    (s.p.ok && s.q.ok && s.r.ok)) = true ∧
    Fix.loss s.x.a s.p ≤ terms a b 0 ∧ Fix.loss s.y.a s.q ≤ terms a b 1 ∧
    Fix.loss s.z.a s.r ≤ terms a b 2
theorem test_ok {f : Bool} {N D W B a b : ℕ}
    (h : direct (G16.Lanes.slab f N D W B b) a b = true) :
    test (slab f N D W B b) a b := by
  simp only [direct,Bool.and_eq_true,Nat.ble_eq] at h
  simp only [test,Bool.and_eq_true]
  exact ⟨h.1.1.1,h.1.1.2,h.1.2,h.2⟩

variable {i j k : Branch} {X Y Z : Interval} {s : Fix.Slab} {a b : ℕ}
theorem concrete (h : test s a b) (x : Fix.Bound s.x i X) (y : Fix.Bound s.y j Y) (z : Fix.Bound s.z k Z) :
    axes i j k X Y Z (Fix.v s.wb) (Fix.v s.wd) a b := by
  let t := {s with L := Fix.total (Fix.loss s.x.a s.p) (Fix.loss s.y.a s.q) (Fix.loss s.z.a s.r)}
  have w : t.geometry = true := Bool.and_eq_true .. |>.mpr ⟨h.1,Nat.ble_eq.mpr le_rfl⟩
  have g := t.geom_sound x y z w
  exact ⟨_,_,_,g.1,g.2.1,g.2.2.1,
    (Fix.err_loss x.length s.p).trans (Nat.cast_le.mpr h.2.1),
    (Fix.err_loss y.length s.q).trans (Nat.cast_le.mpr h.2.2.1),
    (Fix.err_loss z.length s.r).trans (Nat.cast_le.mpr h.2.2.2)⟩

theorem shrink {U V R : Interval} {m e K : ℝ}
    (h : P16.Axis i j k X Y Z m e K)
    (x : U.pts ⊆ X.pts) (y : V.pts ⊆ Y.pts) (z : R.pts ⊆ Z.pts) :
    P16.Axis i j k U V R m e K :=
  ⟨fun _ hu => h.smooth _ (x hu),fun _ hu _ hv _ hr => h.bounds _ (x hu) _ (y hv) _ (z hr)⟩

theorem debit {U : Interval} {K : ℝ} (t : P16.Slice U X a b) (l : X.err K * 8 * P16.S ≤ b) :
    U.err K * 8 * P16.S ≤ a := by
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (sub_pos.mpr X.lt))
  have p := mul_le_mul_of_nonneg_left l (sq_nonneg (U.b-U.a))
  unfold Interval.err at p ⊢
  linarith only [p,t.width]

def useP (N a b : ℕ) := ∀ j<3, prorate N a b j = true
variable {f : Bool} {N D W B T l : ℕ}
theorem slice {x j : ℕ} (r : Line f N D W b x j i) (p : Line f N D W 8 x j i)
    (z : prorate N a b j = true) : P16.Slice r.I p.I (terms a b j) (terms a 8 j) := by
  rw [prorate,Bool.and_eq_true] at z
  exact slice_ok z.2 rfl rfl rfl rfl

theorem getAxes (h : test (slab f N D W B 8) a 8)
    (u : useP N a b ∨ test (slab f N D W B b) a b)
    (x : Line f N D W b (row T l) 0 i)
    (y : Line f N D W b (row T l) 1 j)
    (z : Line f N D W b (row T l) 2 k)
    (p : Line f N D W 8 (row T l) 0 i)
    (q : Line f N D W 8 (row T l) 1 j)
    (r : Line f N D W 8 (row T l) 2 k) :
    axes i j k x.I y.I z.I (Fix.v (center f W)) (Fix.v (radius f W)) a b := by
  rcases u with o|o
  · obtain ⟨_,_,_,A,B',C,d,e,g⟩ := concrete h p.bound q.bound r.bound
    have X := slice x p (o 0 (by decide))
    have Y := slice y q (o 1 (by decide))
    have Z := slice z r (o 2 (by decide))
    exact ⟨_,_,_,shrink A X.inside Y.inside Z.inside,shrink B' Y.inside Z.inside X.inside,
      shrink C Z.inside X.inside Y.inside,debit X d,debit Y e,debit Z g⟩
  · exact concrete o x.bound y.bound z.bound
end T31.Lanes.Tilt
