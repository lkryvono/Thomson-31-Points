module
public import T31.JetWithin

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane.Fix
open Cert T31.Face
noncomputable section

open Set Block
set_option maxRecDepth 8192
variable {q : B4.Pack} {n i j k : ℕ} {a : ℕ → ℕ} {s : ℝ} {f : Cert.Face} {x : B4.Extra}
def cutA (p : ℕ) := at56 (p >>> 768) 0 - U
def cutB (p : ℕ) := at56 (p >>> 768) 1 - U
def meshN (t : Tables) (i : ℕ) := at40 (t.mesh i) 0
def slabN (d : Data) (ep : EP) (i k : ℕ) := atN ep.ss 768 (i*(d.k-1)+k)
def band (d : Data) (e a b k : ℕ) := 2*a≤at40 d.w (e*d.k+k) ∧ at40 d.w (e*d.k+k)≤2*b
structure StripTest (d : Data) (t : Tables) (ep : EP) (m i x y v z : ℕ) : Prop where
  length : x<y
  last : y ≤ 128*(d.k-1)
  good : good12 (atN v 768 0) = true
  layout : projFields (meshN t x) (meshN t y) (atN v 768 0) z (cutA v) (cutB v) = true
  left : validW d (m/2) (x/128) (meshN t x) (cutA v) (cutB v) = true
  right : validW d (m/2) ((y-1)/128) (meshN t y) (cutA v) (cutB v) = true
  above : ∀ k, x/128 ≤ k → k≤(y-1)/128 → within (atN v 768 0) (slabN d ep i k) = true ∧
    (x/128 < k → band d (m/2) (cutA v) (cutB v) k)

theorem slice_eq (u : B4.part q n f x = true) (hi : i<3) (hk : k<q.r.d.k-1) :
    slabN q.r.d f.ep i k = atN (q.rows (dir q.r.d n i)) 768 k := by
  simp only [B4.part,Bool.and_eq_true] at u
  have b := forall_ok u.1.1.1.1.1.2 i hi
  rw [B4.slices,show bindN = (fun x f => f x) from funext (fun x => funext (bind_eq x))] at b
  have z := Nat.eq_of_beq_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp b).1).2
  rw [← z]
  show get 768 f.ep.ss (i*(q.r.d.k-1)+k) = get 768 _ k
  rw [Nat.mul_comm i]
  exact (get_sub 768 f.ep.ss _ i k hk).symm

theorem test_strip (u : B4.part q n f x = true)
    (hj : j<f.cp.ns) (eq : atN (projR f.cp j) 2 12 = i) :
    let p := projR f.cp j
    StripTest q.r.d q.r.t f.ep (dir q.r.d n i) i (atN p 12 0) (atN p 12 1) (proj f.ep j) (p >>> 48) := by
  simp only [B4.part,Bool.and_eq_true] at u
  have b := forall_ok u.1.1.1.2 j hj
  rw [checkProj,show bindN = (fun x f => f x) from funext (fun x => funext (bind_eq x))] at b
  dsimp only at b
  unfold projR at eq
  rw [eq] at b
  simp only [Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq] at b
  obtain ⟨⟨⟨_,l⟩,h⟩,g,fields,⟨v,w⟩,c⟩ := b
  refine ⟨l,h,g,fields,v,w,?_⟩
  intro k lo hi
  let L := atN (projR f.cp j) 12 0/128
  let M := (atN (projR f.cp j) 12 1-1)/128
  change L≤k at lo
  change k≤M at hi
  have H := forall_ok c (k-L) (show k-L<M+1-L by omega)
  rw [show Nat.add (Nat.div (atN (atN f.cp.ss 1544 j) 12 0) 128) (k-L) = k from Nat.add_sub_of_le lo] at H
  refine ⟨(Bool.and_eq_true_iff.mp H).1,fun t => ?_⟩
  have y := (Bool.and_eq_true_iff.mp H).2
  simp only [Bool.or_eq_true,Nat.beq_eq,Bool.and_eq_true,Nat.ble_eq] at y
  exact y.resolve_left (by change L < k at t;omega)

end
end T31.One.Lane.Fix
