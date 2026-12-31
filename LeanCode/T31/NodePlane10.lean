module
public import T31.NodeFan10
@[expose] public section
namespace T31.Node
open T31.One Lane Finset
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 20000
set_option exponentiation.threshold 600
abbrev Plane10 := ℕ → ℕ → ℕ
abbrev Box10 := ℕ → ℕ → ℕ → ℕ

def line (d : ℕ) (f : ℕ → ℕ) := pack (64*d) 9 f
def plane (d e : ℕ) (f : Plane10) := line d (fun i => line e (f i))
def cube (f : Box10) := line 81 (fun i => plane 9 1 (f i))
def Small10 (f : Plane10) := ∀ i, i<9 → Fits 63 9 (f i)

theorem line_add (s : ℕ) (f g : ℕ → ℕ) :
    line s f + line s g = line s (fun i => f i + g i) := pack_add ..
theorem line_scale (s : ℕ) (f : ℕ → ℕ) (k : ℕ) :
    k*line s f = line s (fun i => k*f i) := by
  rw [mul_comm, line,pack_mul]; exact pack_eq fun i _ => mul_comm _ _
theorem plane_add (a b : ℕ) (f g : Plane10) :
    plane a b f + plane a b g = plane a b (fun i j => f i j + g i j) := by
  unfold plane
  simp only [line_add]
theorem plane_scale (a b : ℕ) (f : Plane10) (k : ℕ) :
    k*plane a b f = plane a b (fun i j => k*f i j) := by
  unfold plane
  simp only [line_scale]
theorem cross10 (a b : ℕ) (f g : ℕ → ℕ) :
    line a f * line b g = plane a b (fun i j => f i*g j) := by
  unfold plane
  simp only [← line_scale]
  exact pack_mul ..

theorem line_bound {f : ℕ → ℕ} (a : Fits 63 9 f) : line 1 f < 2^575 := by
  have b : Fits 64 9 (fun i => f i*2) := by
    intro i hi;have := a i hi;change f i*2<2^64;omega
  have u := tight_pack b
  unfold Tight at u
  rw [← pack_mul,← pow_mul] at u
  change pack 64 9 f < 2^575
  omega

theorem k1eq : Node10.k1 = rep (576*8) 9 := by decide +kernel
theorem k2eq : Node10.k2 = rep (64*8) 9 := by decide +kernel
theorem m1eq : Node10.m1 = rep (576*9) 9 * (2^576-1) := by decide +kernel
theorem m2eq : Node10.m2 = rep (64*81) 9 * (rep (64*9) 9 * (2^64-1)) := by decide +kernel

theorem one_lift10 {f : Plane10} (h : Small10 f) :
    (plane 9 1 f * Node10.k1) &&& Node10.m1 = plane 81 1 f := by
  rw [k1eq,m1eq]
  unfold plane line
  exact fan10 (w:=575) (f:=fun i => pack (64*1) 9 (f i)) fun i u => line_bound (h i u)

theorem lift10 {f : Plane10} (h : Small10 f) :
    Node10.lift (plane 9 1 f) = plane 81 9 f := by
  change ((((plane 9 1 f*Node10.k1) &&& Node10.m1)*Node10.k2) &&& Node10.m2) = _
  rw [one_lift10 h,m2eq,rep_mul (by decide),k2eq]
  change ((pack (64*81) 9 (fun i => line 1 (f i)) * rep (64*8) 9) &&& _) = _
  rw [pack_mul]
  have low : rep (64*8) 9 < 2^(64*9*8) := by decide +kernel
  have a : Fits (64*81) 9 (fun i => line 1 (f i) * rep (64*8) 9) := by
    intro i hi
    have e : line 1 (f i) < 2^576 := (line_bound (h i hi)).trans (by decide)
    exact (Nat.mul_lt_mul_of_lt_of_lt e low).trans_eq (by rw [← pow_add])
  let m := rep (64*9) 9 * (2^64-1)
  have b : Fits (64*81) 9 (fun _ => m) := by
    have sm : m < 2^(64*81) := by unfold m;decide +kernel
    exact fun _ _ => sm
  refine (pack_and a b).trans ?_
  unfold plane line m
  apply pack_eq
  intro i hi
  exact fan10 (w:=63) (f:=f i) (h i hi)

end
end T31.Node
