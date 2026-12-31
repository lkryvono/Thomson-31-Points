module
public import T31.DensePack
@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 3500000
namespace T31.One.Lane.Dense
open Finset Cert CaseGeometry
noncomputable section

def lanePass (p m : ℕ) := valid onesDense (Nat.shiftLeft onesDense 95) p m = true
def prefixR (r : ℕ) := bif Nat.beq r 1 then mark92 else 0
def sourceR (d : Data) (n : Pair31) := Nat.shiftRight d.M (idP n * 280)
def lowR (d : Data) (n : Pair31) (j : ℕ) := at40 d.A (idP n * d.k + j)
def rateR (d : Data) (n : Pair31) (j : ℕ) := at40 d.m ((roleP d n - 128) * d.k + j)
def request (d : Data) (n : Pair31) :=
  let u := sourceR d n
  let row0 := rowDense u (tailsDense d)
  let r := roleP d n
  if r ≤ 1 then lanePass (Nat.add row0 (prefixR r)) (askR d u (lowR d n 0))
  else ∀ j, j < d.k → lanePass (Nat.add row0 (Nat.mul Denseq25 (rateR d n j))) (askR d u (lowR d n j))

theorem outer_request {d : Data} {n : Pair31} (h : outerDense d = true)
    (lt : n.1 < n.2) (ne : isEdge (roleP d n) = false) :
    request d n := by
  unfold outerDense at h
  have a := unbind h
  have b := unbind a
  have c := unbind b
  have e := unbind c
  have f := forall_ok e n.2 n.2.isLt
  have g := forall_ok f n.1 lt
  have i := unbind g
  have j := unbind i
  unfold roleP idP at ne
  rw [ne,Bool.cond_false] at j
  have k := unbind j
  have l := unbind k
  have m := unbind l
  unfold request roleP idP
  dsimp only
  split
  · rename_i h1
    rw [Nat.ble_eq_true_of_le h1,Bool.cond_true] at m
    unfold lanePass prefixR mark92
    generalize ho : onesDense = o at m ⊢
    exact m
  rename_i h1
  have neq : Nat.ble (role d (pid n.1 n.2)) 1 = false :=
    Bool.eq_false_iff.mpr (fun z => h1 (Nat.le_of_ble_eq_true z))
  rw [neq,Bool.cond_false] at m
  intro t ht
  exact forall_ok m t ht

def claimR (d : Data) (n : Pair31) (j m i : ℕ) :=
  askR d (sourceR d n) (lowR d n j) ≤ addR d (sourceR d n) m i

theorem pass0 {d : Data} {u a : ℕ} (ha : a<2^40)
    (h : lanePass (rowDense u (tailsDense d)) (askR d u a))
    (i : ℕ) (hi : i<4593) : askR d u a ≤ addR d u 0 i := by
  have ok : Fits 95 4593 (baseR d u) := fun j hj => lt_of_le_of_lt (basic_cost d u j hj) (by decide)
  rw [basis_exp] at h
  rw [addR,mul_zero,add_zero]
  exact valid96 ok (cost95 _ _ ha) h _ hi

theorem pass197 {d : Data} {u a : ℕ} (ha : a<2^40)
    (h : lanePass (rowDense u (tailsDense d)+mark92) (askR d u a))
    (i : ℕ) (hi : i<4593) (lo : 788 ≤ i) : askR d u a ≤ addR d u 0 i := by
  rw [padded_exp] at h
  have a := valid96 (skip_cost d u) (cost95 _ _ ha) h _ hi
  rwa [addI,if_neg (not_lt.mpr lo),← zero_mul (get 96 Denseq25 i),mul_comm 0] at a

theorem claims_free {d : Data} {n : Pair31} (h : request d n) (p : roleP d n ≤ 1)
    (i : ℕ) (hi : i<4593) (lo : roleP d n = 1 → 788 ≤ i) :
    claimR d n 0 0 i := by
  simp only [request,p,if_true] at h
  by_cases q : roleP d n = 1
  · rw [prefixR,q,Nat.beq_refl,Bool.cond_true] at h
    exact pass197 (fetch_lt _ _ _) h i hi (lo q)
  have f : Nat.beq (roleP d n) 1 = false := Bool.eq_false_iff.mpr (fun z => q (Nat.beq_eq.mp z))
  rw [prefixR,f,Bool.cond_false,show ∀ x, Nat.add x 0 = x from fun _ => rfl] at h
  exact pass0 (fetch_lt _ _ _) h i hi

theorem claims_used {d : Data} {n : Pair31} (h : request d n) (p : 128 ≤ roleP d n)
    (j : ℕ) (hj : j<d.k) (i : ℕ) (hi : i<4593) :
    claimR d n j (rateR d n j) i := by
  simp only [request,if_neg (show ¬roleP d n ≤ 1 by omega)] at h
  have q := h j hj
  change lanePass (rowDense (sourceR d n) (tailsDense d) + Denseq25*rateR d n j) _ at q
  rw [extra_exp] at q
  exact valid96 (extra_cost d (sourceR d n) (show rateR d n j<2^40 from fetch_lt _ _ _))
    (cost95 d _ (show lowR d n j<2^40 from fetch_lt _ _ _)) q i hi

theorem rawM_eq (d : Data) (n : Pair31) (l : ℕ) :
    rawM d (sourceR d n) l = chargeM d l n.1 n.2 := by
  unfold rawM chargeM
  split
  · unfold sourceR idP Cert.em at40 atN
    simp only [Nat.shiftRight_eq',← Nat.shiftRight_add,show ∀ x y, Nat.mul x y = x*y from fun _ _ => rfl,show ∀ x y, Nat.add x y = x+y from fun _ _ => rfl]
    rw [show pid n.1 n.2 * 280 + 40*l = 40*(pid n.1 n.2*7+l) by ring]
  rfl
end
end T31.One.Lane.Dense
