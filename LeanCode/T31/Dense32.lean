module
public import T31.DenseCheck
public import T31.RadReal
@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 3500000
namespace T31.One.Lane.Dense
open Finset Cert
noncomputable section

theorem ones_rep : onesDense = rep 96 4593 := by decide +kernel

theorem valid96 {p : ℕ → ℕ} {m : ℕ} (hp : Fits 95 4593 p) (hm : m < 2^95)
    (h : valid onesDense (Nat.shiftLeft onesDense 95) (pack 96 4593 p) m = true)
    (i : ℕ) (hi : i < 4593) : m ≤ p i := by
  exact valid96aux (o:=onesDense) (n:=4593) (p:=p) (m:=m) ones_rep hp hm h i hi

def allR (l : ℕ) := bif Nat.beq l 24 then Denseq24 else bif Nat.beq l 25 then Denseq25 else radDense l
def width40 (x : ℕ) := Nat.beq (Nat.land x (Nat.mul onesDense (Nat.pred (Nat.shiftLeft 1 40)))) x
theorem narrowR : every (fun i => width40 (allR i)) 26 = true := by decide +kernel

theorem maskFits {w n h x : ℕ} (a : h < w) (t : x &&& (rep w n * (2^h-1)) = x) :
    Tight w n x ∧ Fits h n (get w x) := by
  rw [rep_mul (by omega)] at t
  have sm : Fits w n (fun _ => 2^h-1) := fun _ _ =>
    lt_of_le_of_lt (Nat.sub_le ..) (Nat.pow_lt_pow_right (by decide) a)
  have tx : Tight w n x := by
    change x < _
    rw [← t]
    exact lt_of_le_of_lt Nat.and_le_right (tight_pack sm)
  refine ⟨tx,?_⟩
  have fit : Fits w n (get w x) := fun i _ => get_lt w x i
  have k := pack_and fit sm
  rw [pack_get tx,t] at k
  intro i hi
  have ok : Fits w n (fun j => get w x j &&& (2^h-1)) :=
    fun j hj => lt_of_le_of_lt Nat.and_le_left (fit j hj)
  have q : get w x i = get w x i &&& (2^h-1) :=
    (congrArg (fun z => get w z i) k).trans (get_pack ok i hi)
  rw [q,Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (by positivity)

theorem width_test {o v : ℕ}
    (h : Nat.beq (Nat.land v (Nat.mul o (Nat.pred (Nat.shiftLeft 1 40)))) v = true) :
    v &&& (o * (2^40-1)) = v := Nat.eq_of_beq_eq_true h

theorem width_ok {v : ℕ} (t : width40 v = true) :
    Tight 96 4593 v ∧ Fits 40 4593 (get 96 v) := by
  have q := width_test (o:=onesDense) (v:=v) t
  rw [ones_rep] at q
  exact maskFits (by decide) q

theorem rad_small {l : ℕ} (hl : l < 24) :
    Tight 96 4593 (radDense l) ∧ Fits 40 4593 (get 96 (radDense l)) := by
  have q := width_ok (forall_ok narrowR l (by omega))
  simp only [allR,show Nat.beq l 24 = false from Bool.eq_false_iff.mpr (fun z => by have := Nat.beq_eq.mp z; omega),
    show Nat.beq l 25 = false from Bool.eq_false_iff.mpr (fun z => by have := Nat.beq_eq.mp z; omega),Bool.cond_false] at q
  exact q

theorem small24 : Tight 96 4593 Denseq24 ∧ Fits 40 4593 (get 96 Denseq24) :=
  width_ok (forall_ok narrowR 24 (by decide))
theorem small25 : Tight 96 4593 Denseq25 ∧ Fits 40 4593 (get 96 Denseq25) :=
  width_ok (forall_ok narrowR 25 (by decide))

def accum (a : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
 | 0 => a
 | n+1 => Nat.add (accum a f n) (f n)

theorem accum_sum (a : ℕ) (f : ℕ → ℕ) (n : ℕ) :
    accum a f n = a + ∑ j ∈ range n, f j := by
  induction n with
  | zero => simp [accum]
  | succ n ih =>
    rw [accum,ih,sum_range_succ,← add_assoc]
    rfl

theorem taildef (d : Data) : tailsDense d =
    accum (Nat.mul unit Denseq24) (fun i => Nat.mul (radDense (7+i)) (at40 d.tail i)) 17 := by rfl
theorem rowdef (u v : ℕ) : rowDense u v =
    accum v (fun i => Nat.mul (radDense i) (at40 u i)) 7 := by rfl

def rawM (d : Data) (u l : ℕ) := if l<7 then at40 u l else at40 d.tail (l-7)
theorem rawM_lt (d : Data) (u l : ℕ) : rawM d u l < 2^40 := by
  unfold rawM; split <;> exact fetch_lt ..

theorem row_expand (d : Data) (u : ℕ) : rowDense u (tailsDense d) =
    Denseq24 * unit + ∑ l ∈ range 24, radDense l * rawM d u l := by
  rw [rowdef,taildef,accum_sum,accum_sum,show 24=7+17 by decide,sum_range_add]
  have a : ∑ i ∈ range 7, Nat.mul (radDense i) (at40 u i) =
      ∑ i ∈ range 7, radDense i * rawM d u i :=
    sum_congr rfl fun i h => by rw [rawM,if_pos (mem_range.mp h)]; rfl
  have b : ∑ i ∈ range 17, Nat.mul (radDense (7+i)) (at40 d.tail i) =
      ∑ i ∈ range 17, radDense (7+i) * rawM d u (7+i) :=
    sum_congr rfl fun i _ => by rw [rawM,if_neg (by omega),Nat.add_sub_cancel_left]; rfl
  rw [a,b]
  change unit*Denseq24 + _ + _ = _
  rw [mul_comm unit,add_assoc,add_comm (∑ i ∈ range 17, _)]

theorem norm_expand (d : Data) (u : ℕ) :
    Cert.norm d + sigma (at40 u) 7 = ∑ l ∈ range 24, rawM d u l := by
  rw [Cert.norm,sigma_range,sigma_range,show 24=7+17 by decide,sum_range_add,add_comm]
  apply congrArg₂ (·+·)
  · exact sum_congr rfl fun i h => by simp [rawM,mem_range.mp h]
  exact sum_congr rfl fun i _ => by simp [rawM]
end
end T31.One.Lane.Dense
