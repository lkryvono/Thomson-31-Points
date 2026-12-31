module
public import T31.Interval4

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane.Block
open Cert Finset
noncomputable section

variable {f : Row} {n : ℕ}

def preJump (o : ℕ) (f : Row) (k v : ℕ) :=
  let x := at56 v 0
  let l := at56 v 1
  let h := at56 v 2
  let a := at56 v 3
  let b := at56 v 4
  let c := at56 v 5
  unbiased o (diff x U + diff l U + diff h U + diff a U + diff b U + diff c U)
    (pmul f k x U + pmul f (k+2) h U + pmul f (k+4) l U +
     pmul f (k+6) a U + pmul f (k+8) b U + pmul f (k+10) c U)

def jumpN (f : Row) (k v : ℕ) := max (preJump 1 f k v) bulk - bulk

theorem digits56 (x j : ℕ) : at56 x j < 2^56 := get_lt ..
theorem pre_pack {k : ℕ} (a : Columns n f) (s : k<390) (v : ℕ) :
    Bound n (preJump (rep 128 n) f k v) (2*bulk) (fun i => preJump 1 (Slice f i) k v) := by
  have t := (a.prod (k:=k) (by omega) (at56 v 0) U).more (a.prod (k:=k+2) (by omega) (at56 v 2) U)
  have t := t.more (a.prod (k:=k+4) (by omega) (at56 v 1) U)
  have t := t.more (a.prod (k:=k+6) (by omega) (at56 v 3) U)
  have t := t.more (a.prod (k:=k+8) (by omega) (at56 v 4) U)
  have t := t.more (a.prod (k:=k+10) (by omega) (at56 v 5) U)
  rw [add_right_comm (diff (at56 v 0) U) (diff (at56 v 2) U) (diff (at56 v 1) U)] at t
  exact t.unbias (limit6 (digits56 v 0) (digits56 v 1) (digits56 v 2) (digits56 v 3)
    (digits56 v 4) (digits56 v 5))

theorem jump_pack {k : ℕ} (a : Columns n f) (s : k<390) (v : ℕ) :
    Bound n (jump4 (rep 128 n) f k v) bulk (fun i => jumpN (Slice f i) k v) := by
  have r := (pre_pack a s v).max ((repeated n bulk).widen (by decide : bulk≤2*bulk)) (by decide)
  have t := r.sub (repeated n bulk) (fun _ _ => le_max_right ..)
  apply t.ceiling
  intro i hi
  have := r.cap i hi
  omega

def jumpsN (f : Row) (ep : EP) (u len : ℕ) :=
  ∑ j ∈ range (len-1), jumpN f (41+12*j) (atN ep.js 336 (u*len+j+1))

theorem agg_jump {len : ℕ} (a : Columns n f) (s : len≤31) (ep : EP) (u : ℕ) :
    Bound n (sum4 (rep 128 n) f ep u len) (30*bulk) (fun i => jumpsN (Slice f i) ep u len) := by
  have dj (j) (hj : j∈range (len-1)) := jump_pack a (show 41+12*j<390 by
    have := mem_range.mp hj;omega) (atN ep.js 336 (u*len+j+1))
  constructor
  · change sigma (fun j => jump4 (rep 128 n) f (41+12*j) (atN ep.js 336 (u*len+j+1))) (len-1) = _
    rw [sigma_range,sum_congr rfl (fun j hj => (dj j hj).word)]
    simp only [pack,jumpsN,mul_sum]
    rw [sum_comm]
  intro i hi
  have z : jumpsN (Slice f i) ep u len ≤ ∑ _ ∈ range (len-1), bulk :=
    sum_le_sum (fun j hj => (dj j hj).cap i hi)
  rw [sum_const,card_range,smul_eq_mul] at z
  exact le_trans z (Nat.mul_le_mul_right _ (by omega))

end
end T31.One.Lane.Block
