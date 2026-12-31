module
public import T31.R6.Maximum

@[expose] public section
namespace T31.Rims.Vec
open CAP
set_option maxHeartbeats 1400000
abbrev weightBound : ℕ := 137438953472
abbrev angleBound : ℕ := 68719476736
abbrev floorA : ℕ := 604462909807314587353088
def pack (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | m+1 => Nat.add (pack f m) (Nat.shiftLeft (f m) (Nat.mul W m))

theorem pack_ok (f) (m) : pack f m = packSum W m f := by
  induction m with
  | zero => simp [pack,packSum]
  | succ m ih =>
    rw [pack,ih]
    change _ + (f m <<< (W*m)) = _
    rw [Nat.shiftLeft_eq,packSum,packSum,Finset.sum_range_succ]

structure Aff where
  x : ℕ
  w : ℕ
def Aff.val (p : Aff) (r : ℕ) := Nat.sub p.x (Nat.mul r p.w)
def Aff.Good (p : Aff) := Fits p.x U ∧ Fits p.w weightBound ∧
  ∀ j, j<n → floorA ≤ atL p.x j

variable {i r : ℕ}
theorem affine {p : Aff} (z : p.Good) (hr : r ≤ angleBound) :
    Fits (p.val r) U ∧ ∀ j, j<n →
      (atL (p.val r) j:ℤ) = atL p.x j - (r:ℤ)*atL p.w j := by
  have sm : r*weightBound ≤ floorA := by unfold angleBound at hr;unfold weightBound floorA;omega
  have a := z.2.1.mul (lt_of_le_of_lt sm (by decide : floorA < B))
  have no (j) (hj : j<n) : atL (r*p.w) j ≤ atL p.x j :=
    (a.1.2 j hj).trans (sm.trans (z.2.2 _ hj))
  have h := z.1.sub a.1 no (by decide)
  refine ⟨h.1,fun j hj => ?_⟩
  change (atL (p.x-r*p.w) j:ℤ) = _
  rw [h.2 _ hj,Int.ofNat_sub (no _ hj),a.2 _ hj,Int.natCast_mul]

def maxAff (r : ℕ) : List Aff → ℕ
  | [] => 0
  | p::l => larger (p.val r) (maxAff r l)

theorem allMax {ps : List Aff} (h : ∀ p ∈ ps, p.Good) (hr : r ≤ angleBound) :
    Fits (maxAff r ps) U ∧ ∀ p ∈ ps, ∀ j, j<n →
      (atL p.x j:ℤ) - r*(atL p.w j:ℤ) ≤ atL (maxAff r ps) j := by
  induction ps with
  | nil => simp [Fits,maxAff,atL,slot_eq]
  | cons p l ih =>
    have a := affine (h p List.mem_cons_self) hr
    have b := ih (fun q m => h q (List.mem_cons_of_mem _ m))
    have z := max_ok a.1 b.1 (by decide)
    rw [maxAff]
    refine ⟨z.1,?_⟩
    intro q m j hj
    rw [z.2 _ hj,Nat.cast_max]
    rcases List.mem_cons.mp m with rfl|e
    · rw [← a.2 _ hj]
      exact le_max_left ..
    exact le_max_of_le_right (b.2 _ e _ hj)

def corner (ps : List Aff) (r y : ℕ) := Nat.add (maxAff r ps) y

def ok (x y z t : ℕ) := Nat.blt t H && below (Nat.add (Nat.add x y) z) t
theorem triple {x y z t : ℕ} (a : Fits x (U+U)) (b : Fits y (U+U))
    (c : Fits z (U+U)) (e : ok x y z t = true) (hi : i<n) :
    (atL x i:ℤ) + atL y i + atL z i ≤ t := by
  simp only [ok,Bool.and_eq_true,Nat.blt_eq] at e
  have h := a.add b (by decide)
  have f := h.1.add c (by decide)
  have g : atL (x+y+z) i ≤ t := below_ok f.1 (by decide) e.1 e.2 hi
  rw [f.2 _ hi,h.2 _ hi] at g
  exact_mod_cast g

theorem corner_ok {ps : List Aff} {y : ℕ} (h : ∀ p ∈ ps, p.Good) (hr : r ≤ angleBound)
    (hy : Fits y U) :
    Fits (corner ps r y) (U+U) ∧ ∀ p ∈ ps, ∀ j, j<n →
      (atL p.x j:ℤ) - r*(atL p.w j:ℤ) + atL y j ≤ atL (corner ps r y) j := by
  have z := allMax h hr
  have b := z.1.add hy (by decide)
  refine ⟨b.1,?_⟩
  intro p hp j hj
  change _ ≤ (atL (maxAff r ps+y) j:ℤ)
  rw [b.2 _ hj,Int.natCast_add]
  exact add_le_add_left (z.2 p hp j hj) _
end T31.Rims.Vec
