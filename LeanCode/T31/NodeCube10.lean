module
public import T31.NodeBox10
@[expose] public section
namespace T31.Node
open T31.One Lane Finset Cert
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 600

theorem line_const {s : ℕ} (a : 0<s) (k : ℕ) :
    line s (fun _ => k) = rep (64*s) 9 * k := (rep_mul (by omega) _ _).symm

theorem cube_const (k : ℕ) : k*Node10.o729 = cube (fun _ _ _ => k) := by
  have h : Node10.o729 = rep (64*81) 9 * (rep (64*9) 9 * rep (64*1) 9) := by decide +kernel
  unfold cube plane
  rw [h,line_const (s:=81) (by decide),line_const (s:=9) (by decide),line_const (s:=1) (by decide)]
  exact (show ∀ a b c : ℕ, k * (a*(b*c)) = a*(b*(c*k)) by intros;ring) _ _ _

theorem half_cube : Node10.h729 = cube (fun _ _ _ => 2^63) := by
  rw [← cube_const];decide +kernel

theorem line_right (d : ℕ) (f : ℕ → ℕ) (n : ℕ) :
    line d f*n = line d (fun i => f i*n) := pack_mul ..
theorem plane_right (d e : ℕ) (f : Plane10) (n : ℕ) :
    plane d e f*n = plane d e (fun i j => f i j*n) := by
  unfold plane
  simp only [line_right]
theorem takeX (f : ℕ → ℕ) (g : Plane10) :
    line 81 f * plane 9 1 g = cube (fun i j k => f i * g j k) := by
  rw [line_right,cube];simp only [plane_scale]
theorem takeY (f : ℕ → ℕ) (g : Plane10) :
    line 9 f * plane 81 1 g = cube (fun i j k => f j * g i k) := by
  unfold plane cube
  rw [line_scale]
  exact pack_eq fun i _ => cross10 9 1 f (g i)
theorem takeZ (f : ℕ → ℕ) (g : Plane10) :
    line 1 f * plane 81 9 g = cube (fun i j k => f k * g i j) := by
  unfold cube plane
  rw [line_scale]
  apply pack_eq; intro i _
  rw [line_scale]
  apply pack_eq; intro j _
  exact line_right ..

end
end T31.Node
