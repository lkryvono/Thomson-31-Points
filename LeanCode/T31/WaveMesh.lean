module
public import T31.WaveBounds
public import T31.GateJet

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane.Fix
open Cert T31.Face
noncomputable section

open Set Z
set_option maxRecDepth 8192
variable {d : Data} {t : Tables} {k i j : ℕ} {a : ℕ → ℕ}

def Sensor (d : Data) (t : Tables) (a : ℕ → ℕ) :=
  Wave.batch d t a 0 (d.k-1) = true

theorem Sensor.strip (s : Sensor d t a) (p : k<d.k-1) : Wave.strip d t a k = true := by
  have b := forall_ok s k p
  rw [show Nat.add 0 k = k from Nat.zero_add k] at b
  exact b

structure AtNode (d : Data) (t : Tables) (k j : ℕ) : Prop where
  loc : Locations (t.mesh (k*128+j))
  den : DenData (t.mesh (k*128+j) >>> 80) (meshVal t (k*128+j))
  adr : at40 (t.mesh (k*128+j)) 0 = nodeR4 d k j
  poly : PolyRow (t.mesh (k*128+j)) (t.span k) (strideR d k)
  control : Controls (t.mesh (k*128+j))

theorem Sensor.atNode (s : Sensor d t a) (p : k<d.k-1) (u : j ≤ 128) :
    AtNode d t k j := by
  have f := (Bool.and_eq_true_iff.mp (s.strip p)).2
  obtain ⟨y,z⟩ := Bool.and_eq_true_iff.mp (unbind (forall_ok f j (show j<129 by omega)))
  obtain ⟨b,v,h⟩ := fixedR_ok y
  obtain ⟨c,r⟩ := col_ok (d:=d) (t:=t) (k:=k) (j:=j) b z
  exact ⟨b,h,c,r,r.pm,v,fun i hi => (r.eval i hi).1⟩

theorem AtNode.slab (p : AtNode d t k j) (w : SpanK d k) (u : j≤128) :
    Slab (at40 d.kn k) (at40 d.kn (k+1)) (at40 (t.mesh (k*128+j)) 0)
     (at40 (t.mesh (k*128+j)) 0) (meshVal t (k*128+j)) := by
  have v := w.width.trans w.trim
  refine ⟨v,?_,le_rfl,?_,le_rfl,le_rfl⟩
  · rw [p.adr,nodeR4];omega
  rw [p.adr,nodeR4]
  have z := Nat.mul_le_mul_left (geometry d (k+1)-at40 d.kn k) u
  have l := w.width
  have h := w.trim
  omega

theorem Sensor.node {q : B4.Pack} (s : Sensor q.r.d q.r.t a)
    (ht : topology q.r.d = true) (hk : knots q.r.d = true) : EdgeFees q := by
  intro i hi j hj r v h x y
  obtain ⟨lr,ok⟩ := h
  let k := (r-1)/128
  let b := r-k*128
  have m : 2≤q.r.d.k := by
    simp only [knots,Bool.and_eq_true,Nat.ble_eq] at hk
    exact hk.1.1.1.1
  have p : k<q.r.d.k-1 := by unfold k;omega
  have u : b≤128 := by unfold b k;omega
  have row := s.atNode p u
  have T := spanK hk p
  have sl := row.slab T u
  have dn := row.den
  have H := row.control
  have e : k*128+b=r := by unfold b k;omega
  rw [e] at sl dn H
  exact node_pin hk ht (dir_lt ht hi hj) T.last H sl dn ok x y

end
end T31.One.Lane.Fix
