module
public import T31.GuardAgg

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 1500000
namespace T31.One.Lane.Block
open Cert Finset
noncomputable section
def RecordedG (cp : CP) (g : SGrid) (ep : EP) (p : TP) (d : Data) (n hdr r : ℕ) :=
  allow p r = allowance (head4 hdr r) ∧ jumpsTotal d g ep r ≤ charged p r 3 * 2^46 ∧
  ∃ a b c : Slots, PartAtG g.a g.c g.b cp ep 0 r a ∧ PartAtG g.b g.a g.c cp ep 1 r b ∧
    PartAtG g.c g.b g.a cp ep 2 r c ∧
    axisCost d n r g.a 0 1 2 a b c ≤ pushed p r 0 ∧
    axisCost d n r g.b 1 2 0 b c a ≤ pushed p r 1 ∧
    axisCost d n r g.c 2 0 1 c a b ≤ pushed p r 2

def RecoveredG (cp : CP) (g : SGrid) (ep : EP) (p : TP) (d : Data) (n hdr r h : ℕ) :=
   get 72 (head4 hdr r) 0 = h ∧ skip p r = (head4 hdr r).testBit 72 ∧
    ((head4 hdr r).testBit 72 = false → RecordedG cp g ep p d n hdr r)

variable {cp : CP} {g : SGrid} {ep : EP} {p : TP} {d : Data} {n hdr r h : ℕ}

theorem verified_paidG (ok : VerifiedG cp g ep p d n hdr) (u : Enough cp g)
    (len : d.k-1≤31) (j : r<cp.nl) (key : keyed p r h) :
    RecoveredG cp g ep p d n hdr r h := by
  obtain ⟨a,b,c,t,v,w,A,B,C,U,V,W,S⟩ := ok
  unfold ThreeSlots at S
  obtain ⟨e0,e1,P⟩ := billed S j key
  refine ⟨e0,e1,?_⟩
  intro o
  have K := P o
  have bits := K.active
  simp only [Nat.testBit_and,Bool.and_eq_true] at bits
  have j0 := U.2 _ j (used_bit _ j U.1 bits.1)
  have j1 := V.2 _ j (used_bit _ j V.1 bits.2.1)
  have j2 := W.2 _ j (used_bit _ j W.1 bits.2.2)
  have m := hmean d n
  let L := hweight d n
  have h0 := (axis_pack u.a m (L 0) (L 1) (L 2) U.1 V.1 W.1).read (by decide) j
  have h1 := (axis_pack u.b m (L 1) (L 2) (L 0) V.1 W.1 U.1).read (by decide) j
  have h2 := (axis_pack u.c m (L 2) (L 0) (L 1) W.1 U.1 V.1).read (by decide) j
  have h3 := (jump3 u.a u.b u.c len ep).read (by decide) j
  exact ⟨K.charge,h3.symm.trans_le K.total,A r,B r,C r,j0,j1,j2,
     h0.symm.trans_le K.left,h1.symm.trans_le K.mid,h2.symm.trans_le K.right⟩

theorem row_billG {q : B4.Pack} {f : Cert.Face} {x : B4.Extra} (u : Enough f.cp x.g)
    (start : B4.start q = true) (part : B4.part q n f x = true)
    (strong : parallelG q.r.d n f.tp f.cp f.ep x.hdr x.g = true) (j : r<f.cp.nl) (key : keyed f.tp r h) :
    RecoveredG f.cp x.g f.ep f.tp q.r.d n x.hdr r h := by
  simp only [B4.part,Bool.and_eq_true] at part
  have t := forall_ok part.1.1.1.2
  have z := aggs_paidG strong u (fun i hi => proj_small (t i hi))
  simp only [B4.start,knots,Bool.and_eq_true,Nat.ble_eq] at start
  have le : q.r.d.k ≤ 32 := start.1.2.1.1.1.2
  exact verified_paidG z u (by omega) j key
def BoundsOnG (P : Cube) (l h : Fin 3 → ℝ) (d : Data) (n r : ℕ) (g : SGrid) (cp : CP) (ep : EP) :=
  ∀ a b c : Slots, PartAtG g.a g.c g.b cp ep 0 r a → PartAtG g.b g.a g.c cp ep 1 r b →
    PartAtG g.c g.b g.a cp ep 2 r c → PaidRows P l h d n r g ep a b c

theorem row_axesG {cp : CP} {g : SGrid} {ep : EP} {p : TP} {d : Data} {n hdr r : ℕ}
    {l h : Fin 3 → ℝ} {P : Cube} (t : RecordedG cp g ep p d n hdr r)
    (u : CoveredH l h (allowance (head4 hdr r))) (v : BoundsOnG P l h d n r g cp ep) :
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
