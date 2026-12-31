module
public import T31.Parent13

@[expose] public section
set_option maxHeartbeats 1500000
namespace T31.Sorted
open Speed Fix Fix.G13
noncomputable section

/-- Child records retain their own coordinates, field values and widths.
Only the three upper bounds on second derivatives can come from the parent. -/
structure Forest where
  N : ℕ
  W : ℕ
  count : ℕ
  parent : ℕ → ℕ
  rows : ℕ → ℕ

namespace Forest
variable (f : Forest)
def axis (q : ℕ) (j : ℕ) := G.node f.N (field q 16 j)
def p (q : ℕ) : Row := ⟨at64 q 1,at64 q 2,at64 q 3,at64 q 4⟩
def canopy (i : ℕ) :=
  let q := f.parent i
  guard (f.axis q 0) (f.axis q 1) (f.axis q 2) f.W (q >>> 64) (q >>> 192)
def canopies := Lanes.every f.canopy f.count
def fromTop (q : ℕ) :=
  let i := field q 16 3
  let a := f.parent i
  let x := f.axis q 0
  let y := f.axis q 1
  let z := f.axis q 2
  Nat.blt i f.count && wider x (f.axis a 0) && wider y (f.axis a 1) && wider z (f.axis a 2) &&
    (p q).check x y z (at64 q 5) (at64 q 6) (sumLoss x y z (a >>> 192))
def test (i : ℕ) :=
  let q := f.rows i
  bif Nat.beq (field q 16 3) 65535 then
    verify (f.axis q 0) (f.axis q 1) (f.axis q 2) f.W (q >>> 320) (p q)
  else f.fromTop q
def has (i : ℕ) :=
  let q := f.rows i
  proved (f.axis q 0) (f.axis q 1) (f.axis q 2) f.W (p q)

theorem read (ok : f.canopies = true) (i : ℕ) (h : f.test i = true) : f.has i := by
  let q := f.rows i
  intro i0 j k X Y Z a b c l m n s
  change (bif Nat.beq (field q 16 3) 65535 then _ else _) = true at h
  cases b : Nat.beq (field q 16 3) 65535 <;> rw [b] at h
  · change f.fromTop q = true at h
    simp only [fromTop,Bool.and_eq_true,Nat.blt_eq] at h
    obtain ⟨⟨⟨⟨r,x⟩,y⟩,z⟩,p0⟩ := h
    exact inherited x y z (Lanes.all_true ok _ r) p0 l m n s
  · exact direct h l m n s
end Forest
end
end T31.Sorted

-- The local theorem audit includes private lemmas.
