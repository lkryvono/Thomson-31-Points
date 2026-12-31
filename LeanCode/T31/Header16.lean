module
public import T31.Capacity16

@[expose] public section
set_option maxRecDepth 8192
namespace T31.Lanes
open Speed CAP
noncomputable section

def validBits (f : Bool) (n T j : ℕ) :=
  let lo := if f then 5 else 8
  let hi := if f then 5 else 7
  Nat.land (F.ge n (Nat.mul (F.ones n) lo) (F.col n T (base j) 4))
    (F.ge n (Nat.mul (F.ones n) hi) (F.col n T (Nat.add (base j) 4) 4))
def header (f : Bool) (N W n T : ℕ) :=
  roomBook f N W && every (fun j => Nat.beq (validBits f n T j) (F.high n)) 3

theorem col4_bound (x b : ℕ) : cut x b 4 < 2^95 := (cut_lt ..).trans (by decide)
variable {f : Bool} {N W n T j i : ℕ}

theorem validBits_le (hj : j<3) (hi : i<n) (g : flag i (validBits f n T j)) :
    low (row T i) j ≤ (if f then 5 else 8) ∧ upperNib (row T i) j ≤ (if f then 5 else 7) := by
  let a := if f then 5 else 8
  let b := if f then 5 else 7
  have ha : a < 2^95 := by unfold a; split <;> decide
  have hb : b < 2^95 := by unfold b; split <;> decide
  obtain ⟨p,q⟩ := (flag_and ..).mp g
  exact ⟨(flag_ge (times_ones n a) (loCol n T hj) (fun _ _ => ha) (fun _ _ => col4_bound ..) hi).mp p,
    (flag_ge (times_ones n b) (hiCol n T hj) (fun _ _ => hb) (fun _ _ => col4_bound ..) hi).mp q⟩

theorem header_ok (h : header f N W n T = true) : inputOK f N W T n := by
  rw [header,Bool.and_eq_true] at h
  intro j hj i hi
  have e := all_true h.2 j hj
  rw [Nat.beq_eq] at e
  have z := validBits_le hj hi (show flag i (validBits f n T j) by rw [e]; exact flag_high hi)
  cases f
  · have a : upperNib (row T i) j < 8 := Nat.lt_succ_of_le z.2
    have b : low (row T i) j < 9 := Nat.lt_succ_of_le z.1
    exact show InRange N W (row T i) j from ⟨a,b,
      fun k hk => (room_wt h.1 a).2.trans (room_tr h.1 hj hk b).1⟩
  · exact show InFold (row T i) j from ⟨Nat.lt_succ_of_le z.2,Nat.lt_succ_of_le z.1⟩

def ge (f : Bool) (g : F.Shared) (i b : ℕ) :=
  F.ge g.n (F.vertexAll g i) (cost f g b)

theorem ge_ok {B V b k : ℕ} (h : header f N W n T = true)
    (hi : i<27) (hk : k<n) (hv : roomWord (pt V i) = true) (hl : penalty B b < 2^59)
    (p : flag k (ge f (shared f N W V B n T) i b)) :
    need f (row T k) (penalty B b) ≤ value f N W V i (row T k) := by
  have e := header_ok h
  exact (flag_ge (packed_value e V B i hi) (packed_cost f N W V B n T b)
    (room_value hi (by rw [header,Bool.and_eq_true] at h; exact h.1) e hv) (fun a _ => need_lt f _ hl) hk).mp p

end
end T31.Lanes
