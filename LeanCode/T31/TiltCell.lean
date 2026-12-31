module
public import T31.Box16
@[expose] public section
noncomputable section
namespace T31.Face.P16
def endpoint (I : Interval) (v : Bool) : ℝ := if v then I.b else I.a
theorem ep_mem (I : Interval) (v : Bool) : endpoint I v ∈ I.pts := by
  apply Interval.tip_mem
  cases v <;> simp [endpoint, Interval.tip]
def due (d q : ℝ) (v : Bool) := d * (q - if v then 8 else 0)^2 / 128
theorem tilted {I : Interval} {K d q t m : ℝ} {f : ℝ → ℝ}
    (ht : t ∈ I.pts) (h : Curved f I.a I.b K)
    (hd : I.err K * 8 * S ≤ d)
    (tips : ∀ v, m + due d q v ≤ S * f (endpoint I v)) : m ≤ S * f t := by
  have pn := pos_mem I.lt ht
  have h0 := lerp_mono pn (tips false) (tips true)
  have he : 0 ≤ d := le_trans (by unfold Interval.err; have := pos; positivity) hd
  let p := Face.pos I.a I.b t
  have id : bump I.a I.b t = (I.b-I.a)^2*p*(1-p)/2 := by
    have := (sub_pos.mpr I.lt).ne'
    unfold p Face.pos bump
    field_simp
    ring
  have b : S * (K * bump I.a I.b t) ≤ d * p * (1-p)/2 := by
    have y := mul_le_mul_of_nonneg_right (le_max_right 0 K) (bump_nonneg ht)
    apply le_trans (mul_le_mul_of_nonneg_left y pos.le)
    rw [id]
    have z := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd pn.1) (sub_nonneg.mpr pn.2)
    unfold Interval.err at z
    change max 0 K * _ * 8 * S * p * (1-p) ≤ _ at z
    linarith only [z]
  have z := mul_le_mul_of_nonneg_left (h t ht) pos.le
  have s := mul_nonneg he (sq_nonneg (q-8*p))
  simp only [lerp,endpoint,due,Bool.false_eq_true,↓reduceIte] at h0 z
  unfold p at *
  linarith only [b,z,h0,s]
end T31.Face.P16
namespace T31.Face.P16
open Jet
variable {i j k : Branch} {X Y Z : Interval} {r u v : ℝ} {a b c : ℕ}
variable {p : Price} {W : Wt} {T : Tr} {fee : ℤ}
theorem tilted_box {m e A B D : ℝ} {d q : ℕ → ℝ}
    (hx : r ∈ X.pts) (hy : u ∈ Y.pts) (hz : v ∈ Z.pts)
    (ia : Fits i p W T a r) (jb : Fits j p W T b u) (kc : Fits k p W T c v)
    (hm : 0 ≤ m) (he : 0 ≤ e)
    (hi : |i.w-m| ≤ e) (hj : |j.w-m| ≤ e) (hk : |k.w-m| ≤ e)
    (nw : 0 ≤ (W (a/9):ℝ)) (nt : 0 ≤ (W (b/9):ℝ)) (ns : 0 ≤ (W (c/9):ℝ))
    (xa : Axis i j k X Y Z m e A) (yb : Axis j k i Y Z X m e B) (zc : Axis k i j Z X Y m e D)
    (da : X.err A * 8 * S ≤ d 0) (db : Y.err B * 8 * S ≤ d 1) (dc : Z.err D * 8 * S ≤ d 2)
    (tips : ∀ x y z, ∃ t : Vertex, t.Correct i j k (endpoint X x) (endpoint Y y) (endpoint Z z) ∧
      t.Pays (W (a/9)) (W (b/9)) (W (c/9)) fee
        (due (d 0) (q 0) x + due (d 1) (q 1) y + due (d 2) (q 2) z)) :
    (fee:ℝ) ≤ score p W T a b c r u v := by
  rw [← physical ia jb kc,← Branch.rotate i j k,← Branch.rotate j k i]
  refine tilted (f:=fun a => Branch.value k i j a r u) (q:=q 2) hz ((zc.pure hm he hk hi hj).line hx hy) dc ?_
  intro z
  rw [Branch.rotate j k i]
  refine tilted (f:=fun a => Branch.value j k i a (endpoint Z z) r) (q:=q 1) hy ((yb.pure hm he hj hk hi).line (ep_mem Z z) hx) db ?_
  intro y
  rw [Branch.rotate i j k]
  refine tilted (f:=fun a => Branch.value i j k a (endpoint Y y) (endpoint Z z)) (q:=q 0) hx ((xa.pure hm he hi hj hk).line (ep_mem Y y) (ep_mem Z z)) da ?_
  intro x
  obtain ⟨t,h,g⟩ := tips x y z
  have w := (div_le_iff₀ pos).mp (Vertex.lower h g ia.2.1 jb.2.1 kc.2.1 nw nt ns)
  linarith only [w]
end T31.Face.P16
