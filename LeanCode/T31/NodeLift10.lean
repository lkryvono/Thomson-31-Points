module
public import T31.NodeTensor10
@[expose] public section
namespace T31.Node
open T31.Face Cert
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {d : Data} {r : Addr} {i j k : ℕ} {x y z : ℝ} {F : Surface} {T : ℝ}
  {m a f g dead slack height n : ℕ} {l : List (ℕ × ℕ)}

def Segment.frac (X : Segment) := T31.Face.pos X.lo X.hi

def GridAvg (X Y Z : Segment) (x y z : ℝ) (V : Grid10) (i j k : ℕ) :=
  lerp3 (X.frac x) (Y.frac y) (Z.frac z) V i j k

def Hgrid (d : Data) (r : Addr) : Grid10 :=
  fun i j k => H (at9 d r.l r.x i) (at9 d r.l r.y j) (at9 d r.l r.z k)

structure Here10 (X Y Z : Segment) (x y z : ℝ) : Prop where
  vx : X.Valid
  vy : Y.Valid
  vz : Z.Valid
  px : X.inside x
  py : Y.inside y
  pz : Z.inside z

theorem hgrid_safe (t : Here10 (axis d r.l r.x i) (axis d r.l r.y j) (axis d r.l r.z k) x y z) :
    let X := axis d r.l r.x i
    let Y := axis d r.l r.y j
    let Z := axis d r.l r.z k
    H x y z ≤ GridAvg X Y Z x y z (Hgrid d r) i j k + (X.pen+Y.pen+Z.pen) := by
  let X := axis d r.l r.x i
  let Y := axis d r.l r.y j
  let Z := axis d r.l r.z k
  let A := at9 d r.l r.x
  let B := at9 d r.l r.y
  let C := at9 d r.l r.z
  have K := curved3 (X:=A) (Y:=B) (Z:=C) (i:=i) (j:=j) (k:=k)
    (f:=fun a b c => -H a b c) (A:=4) (B:=4) (C:=4) t.px t.py t.pz t.vx.2.1 t.vy.2.1
    (fun _ u _ v => H_curved t.vx.2.1 (show 0 ≤ X.lo by linarith [t.vx.1]) t.vx.2.2
      (Segment.chord t.vy u) (Segment.chord t.vz v))
    (fun a u c v => by
      have h := H_curved t.vy.2.1 (by linarith [t.vy.1]) t.vy.2.2
        (Segment.chord t.vz v) (Segment.chord t.vx u)
      simpa only [H_turn a _ c] using! h)
    (fun a u b v => by
      have h := H_curved t.vz.2.1 (by linarith [t.vz.1]) t.vz.2.2
        (Segment.chord t.vx u) (Segment.chord t.vy v)
      simpa only [H_turn _ a b] using! h)
  change lerp3 (X.frac x) (Y.frac y) (Z.frac z) (fun a b c => -Hgrid d r a b c) i j k -
    4*bump X.lo X.hi x - 4*bump Y.lo Y.hi y - 4*bump Z.lo Z.hi z ≤ -H x y z at K
  have L := lerp3_mul (X.frac x) (Y.frac y) (Z.frac z) (-1) (Hgrid d r) i j k
  simp only [neg_one_mul] at L
  rw [L] at K
  change H x y z ≤ lerp3 (X.frac x) (Y.frac y) (Z.frac z) (Hgrid d r) i j k +
    (X.pen+Y.pen+Z.pen)
  unfold Segment.pen
  linarith only [K,bump_le X.lo X.hi x,bump_le Y.lo Y.hi y,bump_le Z.lo Z.hi z]

def balance10 (s : ℕ) : Grid10 := fun i j k => cash9 s (idx9 i j k)

def Paid10 (d : Data) (F : Surface) (T : ℝ) (r : Addr) (slack i j k : ℕ) :=
  let X := axis d r.l r.x i
  let Y := axis d r.l r.y j
  let Z := axis d r.l r.z k
  X.Valid ∧ Y.Valid ∧ Z.Valid ∧
  ∀ x y z, X.inside x → Y.inside y → Z.inside z →
    T + GridAvg X Y Z x y z (balance10 slack) i j k ≤ F x y z

theorem paid10 (p : Paid10 d F T r slack i j k)
    (e : n = 0 ∨ CheckHeight d r height i j k)
    (t : ∀ x y z, x<2 → y<2 → z<2 → test9 slack height n (idx9 (i+x) (j+y) (k+z)) = true) :
    CellSafe (axis d r.l r.x i) (axis d r.l r.y j) (axis d r.l r.z k) F T := by
  intro x y z hx hy hz dom
  let X := axis d r.l r.x i
  let Y := axis d r.l r.y j
  let Z := axis d r.l r.z k
  let P := X.pen+Y.pen+Z.pen
  have B : Corners i j k (fun a b c => ratio9 n*(Hgrid d r a b c+P) ≤ balance10 slack a b c) := by
    intro a b c ha hb hc
    obtain ⟨u,hu,rfl⟩ : ∃ w, w<2 ∧ a=i+w := ⟨a-i,by omega,by omega⟩
    obtain ⟨v,hv,rfl⟩ : ∃ w, w<2 ∧ b=j+w := ⟨b-j,by omega,by omega⟩
    obtain ⟨w,hw,rfl⟩ : ∃ s, s<2 ∧ c=k+s := ⟨c-k,by omega,by omega⟩
    have q := test9_sound (t u v w hu hv hw)
    rcases e with rfl|e
    · simp only [ratio9,Nat.cast_zero,zero_div,zero_mul] at q ⊢
      exact q
    apply le_trans _ q
    apply mul_le_mul_of_nonneg_left _ (by unfold ratio9;positivity)
    simp only [Hgrid,P,← add_assoc]
    exact e u v w hu hv hw
  obtain ⟨A,C,D,G⟩ := p
  have h := lerp3_mono (pos_mem A.2.1 hx) (pos_mem C.2.1 hy) (pos_mem D.2.1 hz) B
  rw [lerp3_mul,lerp3_add,lerp3_const] at h
  have safe := hgrid_safe (r:=r) (i:=i) (j:=j) (k:=k) (d:=d)
    (show Here10 X Y Z x y z from ⟨A,C,D,hx,hy,hz⟩)
  have W := mul_nonneg (show 0 ≤ ratio9 n by unfold ratio9;positivity)
    ((supportOK x y z dom).trans safe)
  exact (le_add_of_nonneg_right (W.trans h)).trans (G x y z hx hy hz)

theorem check10_ok (ok : check9 m a f g dead slack height l = true)
    (geo : AtMask g (Paid10 d F T r slack)) (dz : AxisBits d r dead Dead)
    (hg : l=[] ∨ AtMask g (CheckHeight d r height)) :
    Pending d F T r m f := by
  change (included m a f dead (beta9 slack height l) &&
    included9 (a ||| beta9 slack height l) g && pass9 a slack) = true at ok
  simp only [Bool.and_eq_true] at ok
  intro unresolved
  refine combine ok.1.1 ?_ unresolved ?_ ?_
  · intro i j k hi hj hk b
    have q : bit g i j k := included9_ok ok.1.2 (by simp [Nat.testBit_or,show a.testBit _ = true from b])
    exact paid10 (height:=height) (geo i j k hi hj hk q) (Or.inl rfl)
      (fun _ _ _ u v w => zero9_ok (pass9_ok ok.2 hi hj hk b u v w) height)
  · intro i j k hi hj hk b
    exact dead_safe supportOK (dz i j k hi hj hk b) F T
  intro i j k hi hj hk b
  have q : bit g i j k := included9_ok ok.1.2 (by
    simp [Nat.testBit_or,show (beta9 slack height l).testBit _ = true from b])
  rcases hg with rfl|hg
  · simp [bit,beta9] at b
  obtain ⟨n,t⟩ := beta9_ok b
  exact paid10 (n:=n) (geo i j k hi hj hk q) (Or.inr (hg i j k hi hj hk q))
    fun _ _ _ u v w => eight9_ok t u v w

end
end T31.Node
