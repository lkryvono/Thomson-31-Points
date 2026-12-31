module
public import T31.ParallelPay

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane.Block
open Cert Finset
noncomputable section

def axisCost (d : Data) (n r : ℕ) (g : Row) (i j k : ℕ) (a b c : Slots) :=
  axisN (Slice g r) (mean d n) (weight d n i) (weight d n j) (weight d n k) a b c
def jumpsTotal (d : Data) (g : SGrid) (ep : EP) (r : ℕ) :=
  jumpsN (Slice g.a r) ep 0 (d.k-1) + jumpsN (Slice g.b r) ep 1 (d.k-1) +
  jumpsN (Slice g.c r) ep 2 (d.k-1)
def Recorded (cp : CP) (g : SGrid) (ep : EP) (p : TP) (d : Data) (n hdr r : ℕ) :=
  allow p r = allowance (head4 hdr r) ∧ jumpsTotal d g ep r ≤ charged p r 3 * 2^46 ∧
  ∃ a b c : Slots, PartAt g.a g.c g.b cp ep 0 r a ∧ PartAt g.b g.a g.c cp ep 1 r b ∧
    PartAt g.c g.b g.a cp ep 2 r c ∧
    axisCost d n r g.a 0 1 2 a b c ≤ pushed p r 0 ∧
    axisCost d n r g.b 1 2 0 b c a ≤ pushed p r 1 ∧
    axisCost d n r g.c 2 0 1 c a b ≤ pushed p r 2

def Recovered (cp : CP) (g : SGrid) (ep : EP) (p : TP) (d : Data) (n hdr r h : ℕ) :=
   get 72 (head4 hdr r) 0 = h ∧ skip p r = (head4 hdr r).testBit 72 ∧
    ((head4 hdr r).testBit 72 = false → Recorded cp g ep p d n hdr r)

variable {cp : CP} {g : SGrid} {ep : EP} {p : TP} {d : Data} {n hdr r h : ℕ}

theorem verified_paid (ok : Verified cp g ep p d n hdr) (u : Enough cp g)
    (len : d.k-1≤31) (j : r<cp.nl) (key : keyed p r h) :
    Recovered cp g ep p d n hdr r h := by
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

theorem row_bill {q : B4.Pack} {f : Cert.Face} {x : B4.Extra} (u : Enough f.cp x.g)
    (start : B4.start q = true) (part : B4.part q n f x = true)
    (j : r<f.cp.nl) (key : keyed f.tp r h) :
    Recovered f.cp x.g f.ep f.tp q.r.d n x.hdr r h := by
  simp only [B4.part,Bool.and_eq_true] at part
  have t := forall_ok part.1.1.1.2
  have z := aggs_paid part.1.2 u (fun i hi => proj_small (t i hi))
  simp only [B4.start,knots,Bool.and_eq_true,Nat.ble_eq] at start
  have le : q.r.d.k ≤ 32 := start.1.2.1.1.1.2
  exact verified_paid z u (by omega) j key

end
end T31.One.Lane.Block
