module
public import T31.NodePerm10
public import T31.NodeSum10
@[expose] public section
namespace T31.Node
open T31.One Lane Lane.Form Cert T31.Face
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

-- Generalization of `NodeSum10.Cell` and `paid_trio` to permuted directions
-- and odd orientations. Only the side hypotheses and conclusion change.
structure Trio10.SortedCell (t : Trio10) (d : Data) (f a b c : ℕ) (odd : Bool) (X Y Z : Segment) (i j k : ℕ) : Prop where
  vx : X.Valid
  vy : Y.Valid
  vz : Z.Valid
  s0 : ∀ x, X.inside x → t.s0.Valid (fee10 d f a odd x) i (X.frac x) x
  s1 : ∀ y, Y.inside y → t.s1.Valid (fee10 d f b odd y) j (Y.frac y) y
  s2 : ∀ z, Z.inside z → t.s2.Valid (fee10 d f c odd z) k (Z.frac z) z
  g0 : ∀ x y z, X.inside x → Y.inside y → Z.inside z →
    t.g0.Valid t.s0.κ i j k (X.frac x) (Y.frac y) (Z.frac z) x y z
  g1 : ∀ x y z, X.inside x → Y.inside y → Z.inside z →
    t.g1.Valid t.s1.κ j k i (Y.frac y) (Z.frac z) (X.frac x) y z x
  g2 : ∀ x y z, X.inside x → Y.inside y → Z.inside z →
    t.g2.Valid t.s2.κ k i j (Z.frac z) (X.frac x) (Y.frac y) z x y
  a : ∀ x y z, X.inside x → Y.inside y → Z.inside z →
    t.a.Valid i j k (X.frac x) (Y.frac y) (Z.frac z) x y z

theorem paid_sorted {t : Trio10} {d : Data} {f a b c i j k slack : ℕ} {odd : Bool} {n : Addr} {T : ℝ}
    (h : t.SortedCell d f a b c odd (axis d n.l n.x i) (axis d n.l n.y j) (axis d n.l n.z k) i j k)
    (e : t.h.Valid (weight d f a) (weight d f b) (weight d f c))
    (g : Corners i j k fun a b c =>
      T + balance10 slack a b c + 6 - (t.s0.σ+t.s1.σ+t.s2.σ) ≤ t.value a b c) :
    Paid10 d (price10 d f a b c odd) T n slack i j k := by
  refine ⟨h.vx,h.vy,h.vz,fun x y z hx hy hz => ?_⟩
  have px := pos_mem h.vx.2.1 hx
  have py := pos_mem h.vy.2.1 hy
  have pz := pos_mem h.vz.2.1 hz
  have m := lerp3_mono px py pz (V := fun a b c => (T + 6 - (t.s0.σ+t.s1.σ+t.s2.σ)) + balance10 slack a b c)
    (W := t.value) (i := i) (j := j) (k := k) (fun a b c ha hb hc => by
      have := g a b c ha hb hc
      dsimp only
      linarith only [this])
  rw [lerp3_add,lerp3_const] at m
  have b := Trio10.bound px py pz (h.s0 x hx) (h.s1 y hy) (h.s2 z hz) (h.g0 x y z hx hy hz)
    (h.g1 x y z hx hy hz) (h.g2 x y z hx hy hz) e (h.a x y z hx hy hz)
  unfold price10 GridAvg Segment.frac at *
  linarith only [m,b]

def rate10 (v : Node10.Face) : Rate10 := ⟨fp28 v.hm,fp28 v.d0,fp28 v.d1,fp28 v.d2⟩
def rateBool10 (v : Node10.Face) (u w z : ℕ) :=
  Nat.ble ((v.hm+v.d0)*100000000000) (Nat.shiftLeft u 28) &&
  Nat.ble ((v.hm+v.d1)*100000000000) (Nat.shiftLeft w 28) &&
  Nat.ble ((v.hm+v.d2)*100000000000) (Nat.shiftLeft z 28)

theorem rate10_bound {v : Node10.Face} {u w z : ℕ} (h : rateBool10 v u w z = true) :
    (rate10 v).Valid u w z := by
  have K {x y t : ℕ} (p : Nat.ble ((x+y)*100000000000) (Nat.shiftLeft t 28) = true) :
      fp28 x + fp28 y ≤ measuredP t := by
    change Nat.ble ((x+y)*100000000000) (t <<< 28) = true at p
    rw [Nat.ble_eq,Nat.shiftLeft_eq] at p
    have H := Nat.cast_le (α:=ℝ) |>.mpr p
    push_cast at H
    unfold fp28 measuredP scale
    linarith only [H]
  simp only [rateBool10,Bool.and_eq_true] at h
  exact ⟨fp28_nn _,fp28_nn _,fp28_nn _,fp28_nn _,K h.1.1,K h.1.2,K h.2⟩

def Layout10 (d : Data) (f a b c : ℕ) (odd : Bool) (n : Addr) (g : ℕ) (t : Trio10) :=
  AtMask g fun i j k => t.SortedCell d f a b c odd
    (axis d n.l n.x i) (axis d n.l n.y j) (axis d n.l n.z k) i j k

def LaneOK10 (t : Trio10) (slack : ℕ) (v : Node10.Face) :=
  ∀ i j k, i<9 → j<9 → k<9 → fp56 v.goal + balance10 slack i j k ≤ t.value i j k

theorem node10 {d : Data} {f a b c : ℕ} {odd : Bool} {n : Addr} {t : Trio10}
    {v : Node10.Face} {T : ℝ} {m acc fail g dead slack height : ℕ} {l : List (ℕ × ℕ)}
    (ck : check9 m acc fail g dead slack height l = true)
    (rates : rateBool10 v (weight d f a) (weight d f b) (weight d f c) = true)
    (h : t.h = rate10 v)
    (goal : T+6-(t.s0.σ+t.s1.σ+t.s2.σ) ≤ fp56 v.goal)
    (num : LaneOK10 t slack v) (lay : Layout10 d f a b c odd n g t)
    (dz : AxisBits d n dead Dead)
    (hg : l=[] ∨ AtMask g (CheckHeight d n height)) :
    Pending d (price10 d f a b c odd) T n m fail := by
  refine check10_ok ck ?_ dz hg
  intro i j k hi hj hk z
  refine paid_sorted (lay i j k hi hj hk z) (h.symm ▸ rate10_bound rates) ?_
  intro x y z u v w
  have q := num x y z (by omega) (by omega) (by omega)
  linarith only [q,goal]

end
end T31.Node
