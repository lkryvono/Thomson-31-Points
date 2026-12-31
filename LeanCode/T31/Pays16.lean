module
public import T31.Header16
public import T31.Cuboid16

@[expose] public section
set_option maxRecDepth 8192
namespace T31.Lanes
open Speed
noncomputable section

def target (f : Bool) (x : ℕ) : ℤ := (word x:ℤ)-(bias f:ℤ)
theorem gross_pays {f : Bool} {v x l a b c e g h : ℕ}
    (p : need f x l ≤ gross v a b c e g h) :
    (Fix.vertex v a b c).Pays e g h (target f x) l := by
  have hb : bias f ≤ 4*C := by cases f <;> decide
  have z : ((need f x l:ℕ):ℝ) ≤ ((gross v a b c e g h:ℕ):ℝ) := by exact_mod_cast p
  unfold need gross at z
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_add,Nat.cast_sub hb] at z
  push_cast at z
  rw [Fix.castS] at z
  simp only [Face.P16.Vertex.Pays,Fix.vertex,Fix.amt,target]
  push_cast
  change Fix.sc * _ ≤ Fix.sc * _ + _ + _ + _
  linarith only [z]

def tip (f : Bool) (N W v x i : ℕ) :=
  Fix.vertex v (pay f N W x 0 (tier i)) (pay f N W x 1 (mid i)) (pay f N W x 2 (top i))

variable {f : Bool} {N W T n V B i b k : ℕ}
theorem ge_pays (h : header f N W n T = true)
    (hi : i<27) (hk : k<n) (hv : roomWord (pt V i) = true) (hl : penalty B b < 2^59)
    (p : flag k (ge f (shared f N W V B n T) i b)) :
    (tip f N W (pt V i) (row T k) i).Pays (wtAt W (row T k) 0) (wtAt W (row T k) 1)
      (wtAt W (row T k) 2) (target f (row T k)) (penalty B b) :=
  gross_pays (ge_ok h hi hk hv hl p)

theorem adj_hi (W u : ℕ) : (wt W u:ℝ)*1.12 ≤ (adj W u:ℝ) := by
  have h := Fix.div_hi (112*wt W u) (show (0:ℕ)<100 by decide)
  unfold adj
  push_cast at h
  linarith

theorem cash_amount {t : ℝ} {x j d : ℕ} (h : InRange N W x j) (hd : d<3)
    (ht : Fix.amt (trg (pos N j d) (low x j)) ≤ t) :
    Fix.amt (cash N W x j d) ≤ t - (wtAt W x j:ℝ)*1.12 := by
  simp only [cash,Fix.amt,wtAt]
  rw [Nat.cast_sub (h.2.2 d hd)]
  unfold Fix.amt at ht
  linarith only [ht,adj_hi W (upperNib x j)]
end
end T31.Lanes
