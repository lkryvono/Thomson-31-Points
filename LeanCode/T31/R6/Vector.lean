module
public import T31.R6.Lanes

@[expose] public section
namespace T31.Rims.Vec
open CAP
set_option maxHeartbeats 1000000
abbrev W : ℕ := 96
abbrev n : ℕ := 125
abbrev H : ℕ := 39614081257132168796771975168
abbrev B : ℕ := 79228162514264337593543950336
abbrev A : ℕ := 1208925819614629174706176
abbrev U : ℕ := 2417851639229258349412352
def spray (x : ℕ) := Nat.mul x (ones W n)
def atL (x j : ℕ) := slot W x j
def Fits (x m : ℕ) := x < 2^(W*n) ∧ ∀ j, j<n → atL x j ≤ m
def rep (f : ℕ → ℕ) := packSum W n f
variable {x y s t j : ℕ}

theorem hs : H = 2^95 := by decide
theorem bs : B = 2^W := by decide
theorem fits (f : ℕ → ℕ) (h : ∀ i, i<n → f i ≤ s) (l : s<B) (eq : x = rep f) :
    Fits x s ∧ ∀ i, i<n → atL x i = f i := by
  have sm (i) (hi : i<n) : f i < 2^W := lt_of_le_of_lt (h i hi) l
  rw [eq]
  have z (i) (hi : i<n) : atL (rep f) i = f i := slot_packSum _ _ _ sm i hi
  exact ⟨⟨packSum_lt _ _ _ sm,fun i hi => (z i hi).trans_le (h i hi)⟩,z⟩

theorem Fits.as_rep (h : Fits x s) : rep (atL x) = x := packSum_slot _ _ _ h.1
theorem rep_spray (x) : spray x = rep (fun _ => x) := by
  rw [spray,ones_eq _ _ (by decide),rep,packSum_const _ _ x];rfl
theorem spray_ok (h : x<B) : Fits (spray x) x ∧ ∀ i, i<n → atL (spray x) i = x :=
  fits _ (fun _ _ => le_rfl) h (rep_spray _)

theorem Fits.add (a : Fits x s) (b : Fits y t) (h : s+t < B) :
    Fits (x+y) (s+t) ∧ ∀ i, i<n → atL (x+y) i = atL x i + atL y i := by
  apply fits _ (fun i hi => Nat.add_le_add (a.2 i hi) (b.2 i hi)) h
  exact (packSum_add W n (atL x) (atL y)).trans (congrArg₂ Nat.add a.as_rep b.as_rep) |>.symm

theorem Fits.sub (a : Fits x s) (b : Fits y t) (h : ∀ j, j<n → atL y j ≤ atL x j)
    (sm : s<B) : Fits (x-y) s ∧ ∀ i, i<n → atL (x-y) i = atL x i - atL y i := by
  apply fits _ (fun i hi => (Nat.sub_le _ _).trans (a.2 i hi)) sm
  have e := packSum_sub W n (atL x) (atL y) h
  rw [show packSum W n (atL x) = x from a.as_rep,show packSum W n (atL y) = y from b.as_rep] at e
  exact e

theorem Fits.mul (a : Fits x s) (h : t*s<B) :
    Fits (t*x) (t*s) ∧ ∀ i, i<n → atL (t*x) i = t*atL x i := by
  apply fits _ (fun i hi => Nat.mul_le_mul_left t (a.2 i hi)) h
  exact ((packSum_mul W n t (atL x)).trans (congrArg (t * ·) a.as_rep)).symm

def high (x y : ℕ) := Nat.land (Nat.sub (Nat.add (spray H) x) y) (spray H)
def bits (x y : ℕ) := Nat.mul (B-1) (Nat.shiftRight (high x y) 95)
def larger (x y : ℕ) :=
  let m := bits x y
  Nat.add (Nat.land x m) (Nat.land y (Nat.sub (spray (B-1)) m))

theorem high_ok (a : Fits x s) (b : Fits y t) (p : s<H) (q : t<H) :
    high x y = rep (fun i => H*(if atL y i ≤ atL x i then 1 else 0)) := by
  have r := spray_ok (x:=H) (by decide)
  have f := r.1.add a (by unfold B;unfold H at *;omega)
  have g := f.1.sub b (fun j hj => by
    rw [f.2 _ hj,r.2 _ hj];exact (b.2 _ hj).trans (by omega)) (by unfold B;unfold H at *;omega)
  let z := spray H + x - y
  have e := packSum_and W n (atL z) (fun _ => H) (fun _ _ => slot_lt _ _ _) (fun _ _ => by decide)
  rw [show packSum W n (atL z) = z from g.1.as_rep,
    show packSum W n (fun _ => H) = spray H from (rep_spray H).symm] at e
  refine e.trans (packSum_congr W n fun j hj => ?_)
  have sm : atL z j < 2^W := slot_lt _ _ _
  have aux := and_hi W 95 (atL z j) (by decide) sm
  rw [show 2^W-2^95=H by decide,← hs] at aux
  rw [aux]
  congr 1
  unfold z
  rw [g.2 _ hj,f.2 _ hj,r.2 _ hj]
  have l := a.2 j hj
  have h := b.2 j hj
  unfold H at *
  split <;> omega
end T31.Rims.Vec
