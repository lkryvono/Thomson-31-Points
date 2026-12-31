module
public import T31.NodePlane10
@[expose] public section
namespace T31.Node
open T31.One Lane Finset Cert
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 600

def BoxFit (f : Box10) := ∀ i j k, i<9 → j<9 → k<9 → f i j k < 2^64
theorem cube_congr {f g : Box10} (h : ∀ i j k, i<9 → j<9 → k<9 → f i j k = g i j k) :
    cube f = cube g := by
  unfold cube plane line
  exact pack_eq fun i a => pack_eq fun j b => pack_eq fun k c => h i j k a b c
theorem cube_add (f g : Box10) :
    cube f + cube g = cube (fun i j k => f i j k + g i j k) := by
  unfold cube
  simp only [line_add,plane_add]
theorem cube_scale (f : Box10) (k : ℕ) :
    k*cube f = cube (fun i j l => k*f i j l) := by
  unfold cube
  simp only [line_scale,plane_scale]
theorem cube_sub {f g : Box10} (h : ∀ i j k, i<9 → j<9 → k<9 → g i j k ≤ f i j k) :
    cube f - cube g = cube (fun i j k => f i j k - g i j k) := by
  have e : cube f = cube (fun i j k => f i j k - g i j k) + cube g := by
    rw [cube_add]; exact cube_congr fun _ _ _ a b c => (Nat.sub_add_cancel (h _ _ _ a b c)).symm
  rw [e,Nat.add_sub_cancel]

variable {f g : Box10}
theorem BoxFit.row (h : BoxFit f) {i j : ℕ} (a : i<9) (b : j<9) :
    Fits 64 9 (f i j) := fun _ c => h _ _ _ a b c
theorem BoxFit.sheet (h : BoxFit f) {i : ℕ} (a : i<9) :
    Fits (64*9) 9 (fun j => line 1 (f i j)) := by
  intro j hj
  rw [pow_mul]
  exact tight_pack (h.row a hj)
theorem BoxFit.block (h : BoxFit f) : Fits (64*81) 9 (fun i => plane 9 1 (f i)) := by
  intro i hi
  rw [show 64*81=64*9*9 by decide,pow_mul 2 (64*9) 9]
  exact tight_pack (h.sheet hi)

theorem cube_and (u : BoxFit f) (v : BoxFit g) :
    cube f &&& cube g = cube (fun i j k => f i j k &&& g i j k) := by
  unfold cube plane line
  refine (pack_and u.block v.block).trans ?_
  apply pack_eq;intro i hi
  refine (pack_and (u.sheet hi) (v.sheet hi)).trans ?_
  exact pack_eq fun j hj => pack_and (u.row hi hj) (v.row hi hj)

theorem cube_at (u : BoxFit f) {i j k : ℕ} (a : i<9) (b : j<9) (c : k<9) :
    entry9 (cube f) (idx9 i j k) = f i j k := by
  have l (x n : ℕ) : entry9 x n = get 64 x n := by
    change ((x >>> (64*n)) % 2^64) = _
    rw [Lane.get,fetch,Nat.shiftRight_eq_div_pow,pow_mul]
  rw [l,idx9,add_assoc,← get_sub 64 _ 81 i _ (by omega)]
  have w : atN (cube f) (64*81) i = plane 9 1 (f i) := get_pack u.block _ a
  rw [w,← get_sub 64 _ 9 j k c]
  have z : atN (plane 9 1 (f i)) (64*9) j = line 1 (f i j) := get_pack (u.sheet a) _ b
  rw [z]
  exact get_pack (u.row a b) _ c

end
end T31.Node
