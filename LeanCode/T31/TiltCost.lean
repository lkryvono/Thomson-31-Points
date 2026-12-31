module
public import T31.TiltSquare
@[expose] public section
noncomputable section
namespace T31.Lanes.Tilt
open CAP Speed G16.Red
set_option maxRecDepth 8192
def start (b : ℕ) := if Nat.beq b 8 then 0 else b*12
def key (b j : ℕ) := start b + 4*j
def side (b j : ℕ) (v : Bool) := if v then upperIndex b j else lowerIndex b j
theorem sideEnd (b j : ℕ) (v : Bool) : isEnd b j (side b j v) := by
  cases v <;> simp [side,isEnd]
def coeff (a Q b j : ℕ) (v : Bool) (i : ℕ) := terms a b j * sq (digit Q (key b j) i) v
def vec (a Q b n j : ℕ) (v : Bool) := choose (square n Q (key b j) (terms a b j)) v
def needT (f : Bool) (x u v w : ℕ) := need f x 1 + 78125000 * (u+(v+w))
def costT (f : Bool) (g : F.Shared) (u v w : ℕ) :=
  Speed.S*(g.vec + F.ones g.n*(4*C-bias f+1)) + 78125000 * (u+(v+w))
theorem vecEq (a Q b n j : ℕ) (v : Bool) :
    vec a Q b n j v = packSum 96 n (coeff a Q b j v) := squareEq ..
theorem costEq (f : Bool) (N W V B n T a Q b : ℕ) (x y z : Bool) :
    costT f (shared f N W V B n T) (vec a Q b n 0 x) (vec a Q b n 1 y) (vec a Q b n 2 z) =
    packSum 96 n (fun i => needT f (row T i) (coeff a Q b 0 x i) (coeff a Q b 1 y i)
      (coeff a Q b 2 z i)) := by
  simp only [costT,shared,vecEq]
  rw [col _ (show 0+48≤96 by decide),times_ones]
  simp only [← packSum_add,← packSum_mul]
  rfl
variable {f : Bool} {N W V B n T a Q b i k : ℕ}
theorem smallCost (f : Bool) (t Q i : ℕ) (x y z : Bool) (h : ∀ j<3, terms a b j < 2^50) :
    needT f t (coeff a Q b 0 x i) (coeff a Q b 1 y i) (coeff a Q b 2 z i) < 2^95 := by
  have sm : ∀ j<3, ∀ v, coeff a Q b j v i ≤ 2^50 * 225 := fun j hj v =>
    Nat.mul_le_mul (h j hj).le (sq_le _ (dlt Q (key b j) i) v)
  have s0 := sm 0 (by decide) x
  have s1 := sm 1 (by decide) y
  have s2 := sm 2 (by decide) z
  have := cut_lt t 0 48
  unfold needT need word Speed.S C
  omega

theorem grossT {r l u v w p q s X Y Z : ℕ}
    (h : needT f l u v w ≤ gross r p q s X Y Z) :
    (Fix.vertex r p q s).Pays X Y Z (target f l) ((u:ℝ)/128+v/128+w/128) := by
  have hb : bias f ≤ 4*C := by cases f <;> decide
  have z : ((needT f l u v w:ℕ):ℝ) ≤ ((gross r p q s X Y Z:ℕ):ℝ) := by exact_mod_cast h
  unfold needT need gross at z
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_add,Nat.cast_add,Nat.cast_sub hb] at z
  push_cast at z
  rw [Fix.castS] at z
  simp only [Face.P16.Vertex.Pays,Fix.vertex,Fix.amt,target]
  push_cast
  change Fix.sc * _ ≤ Fix.sc * _ + _ + _ + _
  unfold Fix.sc at *
  linarith only [z]

theorem pairFlag {j : ℕ} {u : Sides} {fn : ℕ → ℕ → ℕ}
    (h : flag k (pairAt b j u fn)) (v : Bool) :
    flag k (fn (side b j v) (choose u v)) := by
  rw [pairAt,flag_and] at h
  cases v
  · exact h.1
  · exact h.2
def result (f : Bool) (g : F.Shared) (a Q b : ℕ) :=
  pairAt b 2 (square g.n Q (key b 2) (terms a b 2)) fun z w =>
  pairAt b 1 (square g.n Q (key b 1) (terms a b 1)) fun y v =>
  pairAt b 0 (square g.n Q (key b 0) (terms a b 0)) fun x u =>
    F.ge g.n (F.vertexAll g (ix x y z)) (costT f g u v w)
theorem passEq (f : Bool) (N W V B n T a Q b : ℕ) :
    G16.Red.verdict f (G16.Lanes.shared f N W V B n T) a Q b =
      result f (shared f N W V B n T) a Q b := by
  rw [← G16.shared_eq]
  rfl

theorem pays (h : header f N W n T = true) (hk : k<n) (hv : ∀ i<27, roomWord (pt V i) = true)
    (sm : ∀ j<3, terms a b j < 2^50)
    (p : flag k (result f (shared f N W V B n T) a Q b))
    (x y z : Bool) :
    (tip f N W (pt V (ix (side b 0 x) (side b 1 y) (side b 2 z))) (row T k)
       (ix (side b 0 x) (side b 1 y) (side b 2 z))).Pays
      (wtAt W (row T k) 0) (wtAt W (row T k) 1) (wtAt W (row T k) 2) (target f (row T k))
      (Face.P16.due (terms a b 0) (digit Q (key b 0) k) x +
       Face.P16.due (terms a b 1) (digit Q (key b 1) k) y +
       Face.P16.due (terms a b 2) (digit Q (key b 2) k) z) := by
  have ex := end_lt (sideEnd b 0 x)
  have ey := end_lt (sideEnd b 1 y)
  have ez := end_lt (sideEnd b 2 z)
  have hi := (index ex ey ez).1
  have hw := hv _ hi
  have e := header_ok h
  unfold result at p
  have g := pairFlag (pairFlag (pairFlag p z) y) x
  have r := (flag_ge (packed_value e _ B _ hi) (costEq f N W V B n T a Q b x y z)
    (room_value hi (by rw [header,Bool.and_eq_true] at h; exact h.1) e hw)
    (fun j _ => smallCost f _ Q j x y z sm) hk).mp g
  rw [sq_due _ _ (dlt ..),sq_due _ _ (dlt ..),sq_due _ _ (dlt ..)]
  exact grossT r
end T31.Lanes.Tilt
