module
public import T31.Strip4
public import T31.LaneSurface
public import T31.SizesPages

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane.Block
open Cert Finset
noncomputable section

open Set

def NoGap (l h y z k : ℝ) :=
  (l=h ∧ 0≤k) ∨ Penalized l h y z k

def CoveredH (l h : Fin 3 → ℝ) (k : ℝ) :=
  ∃ x y z : ℝ, x+y+z ≤ k ∧
  (∀ a ∈ Icc (l 1) (h 1), ∀ b ∈ Icc (l 2) (h 2), NoGap (l 0) (h 0) a b x) ∧
  (∀ a ∈ Icc (l 2) (h 2), ∀ b ∈ Icc (l 0) (h 0), NoGap (l 1) (h 1) a b y) ∧
  (∀ a ∈ Icc (l 0) (h 0), ∀ b ∈ Icc (l 1) (h 1), NoGap (l 2) (h 2) a b z)

def PBound (P : ℝ → ℝ) (l h : ℝ) (m j : ℕ) :=
  l < h → payF P l h (max 0 (curveR m)) (jumpR j)

structure PaidRows (P : Cube) (l h : Fin 3 → ℝ) (d : Data) (n r : ℕ) (g : SGrid) (ep : EP)
    (a b c : Slots) : Prop where
  x : ∀ y ∈ Icc (l 1) (h 1), ∀ z ∈ Icc (l 2) (h 2),
    PBound (fun t => P t y z) (l 0) (h 0) (axisCost d n r g.a 0 1 2 a b c) (knotFee d g.a ep r 0)
  y : ∀ z ∈ Icc (l 2) (h 2), ∀ x ∈ Icc (l 0) (h 0),
    PBound (fun t => P x t z) (l 1) (h 1) (axisCost d n r g.b 1 2 0 b c a) (knotFee d g.b ep r 1)
  z : ∀ x ∈ Icc (l 0) (h 0), ∀ y ∈ Icc (l 1) (h 1),
    PBound (fun t => P x y t) (l 2) (h 2) (axisCost d n r g.c 2 0 1 c a b) (knotFee d g.c ep r 2)

theorem finish_axis {P : ℝ → ℝ} {l h y z k : ℝ} {m j r i : ℕ} {p : TP}
    (c : m ≤ pushed p r i) (s : NoGap l h y z k) (t : PBound P l h m j) :
    AxisPaid P l h y z (curveFee p r i) (jumpR j) k := by
  rcases s with ⟨eq,a⟩|q
  · exact Or.inl ⟨eq,Nat.cast_nonneg _,by unfold jumpR;positivity,a⟩
  obtain ⟨C,f,J,u,e⟩ := t q.1
  exact Or.inr ⟨⟨C,f,J,u,e.trans (max_le (Nat.cast_nonneg _) (curveR_paid c))⟩,q⟩

def BoundsOn (P : Cube) (l h : Fin 3 → ℝ) (d : Data) (n r : ℕ) (g : SGrid) (cp : CP) (ep : EP) :=
  ∀ a b c : Slots, PartAt g.a g.c g.b cp ep 0 r a → PartAt g.b g.a g.c cp ep 1 r b →
    PartAt g.c g.b g.a cp ep 2 r c → PaidRows P l h d n r g ep a b c

theorem row_axes {cp : CP} {g : SGrid} {ep : EP} {p : TP} {d : Data} {n hdr r : ℕ}
    {l h : Fin 3 → ℝ} {P : Cube} (t : Recorded cp g ep p d n hdr r)
    (u : CoveredH l h (allowance (head4 hdr r))) (v : BoundsOn P l h d n r g cp ep) :
    AxisData P l h (curveFee p r 0) (curveFee p r 1) (curveFee p r 2) (curveFee p r 3) (allow p r) := by
  obtain ⟨eq,s,a,b,c,A,B,C,U,V,W⟩ := t
  have prices := v a b c A B C
  obtain ⟨x,y,z,pay,X,Y,Z⟩ := u
  rw [eq]
  unfold jumpsTotal at s
  exact ⟨_,_,_,x,y,z,jumpR_paid s,pay,
    fun r hr t ht => finish_axis U (X r hr t ht) (prices.x r hr t ht),
    fun r hr t ht => finish_axis V (Y r hr t ht) (prices.y r hr t ht),
    fun r hr t ht => finish_axis W (Z r hr t ht) (prices.z r hr t ht)⟩

end
end T31.One.Lane.Block
