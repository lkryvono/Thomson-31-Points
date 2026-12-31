module
public import T31.Live4

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 160000
namespace T31.One.Lane
open Cert
noncomputable section

def coord4 (w : Wire) (k : ℕ) := (w.t >>> (12*k)) &&& bits (ones4 w.n) 12
def wholeKey (w : Wire) (k : ℕ) :=
  (ones4 w.n <<< 36) + coord4 w (k%2) + (coord4 w (2+k/2%2) <<< 12) + (coord4 w (4+k/4) <<< 24)
def selectKey (h k : ℕ) :=
  2^36 + atN h 12 (k%2) + atN h 12 (2+k/2%2)*2^12 + atN h 12 (4+k/4)*2^24
def sub12 (w : Wire) (j i : ℕ) := atN (get 168 w.t i) 12 j

theorem coord4_eq (w : Wire) {j : ℕ} (hj : j<6) :
    coord4 w j = pack 168 w.n (sub12 w j) := by
  have sm : Sized w.n 12 (coord4 w j) := by
    apply sized_test (by decide)
    unfold coord4
    rw [Nat.and_comm,Nat.and_assoc,Nat.and_self]
  refine Eq.trans (pack_get sm.1).symm (pack_eq ?_)
  intro i hi
  have m : get 168 (bits (ones4 w.n) 12) i = 2^12-1 := by
    rw [one4,word_mask (by decide),get_pack (show Fits 168 w.n (fun _ => 2^12-1) from
      fun _ _ => show (2:ℕ)^12-1 < 2^168 by decide) i hi]
  rw [coord4,get_and,m,Nat.and_two_pow_sub_one_eq_mod]
  apply Nat.eq_of_testBit_eq
  intro t
  change _ = (get 12 (get 168 w.t i) j).testBit t
  rw [Nat.testBit_mod_two_pow,get_bit,Nat.testBit_shiftRight,get_bit,get_bit]
  by_cases h : t<12
  · simp [h,show 12*j+t<168 by omega,show t<168 by omega,show 12*j+(168*i+t)=168*i+(12*j+t) by omega]
  simp [h]

theorem pack_key (n : ℕ) (A B C : ℕ → ℕ) :
    (ones4 n <<< 36) + pack 168 n A + (pack 168 n B <<< 12) + (pack 168 n C <<< 24)
      = pack 168 n (fun i => 2^36+A i+B i*2^12+C i*2^24) := by
  rw [one4,Nat.shiftLeft_eq,Nat.shiftLeft_eq,Nat.shiftLeft_eq,
    rep_mul (show 0<168 by decide),pack_mul,pack_mul,pack_add,pack_add,pack_add]
theorem wholeKey_eq (w : Wire) {k : ℕ} (hk : k<8) :
    wholeKey w k = pack 168 w.n (fun i => selectKey (get 168 w.t i) k) := by
  have h1 := coord4_eq w (show k%2 < 6 by omega)
  have h2 := coord4_eq w (show 2+k/2%2 < 6 by omega)
  have h3 := coord4_eq w (show 4+k/4 < 6 by omega)
  have q := pack_key w.n (sub12 w (k%2)) (sub12 w (2+k/2%2)) (sub12 w (4+k/4))
  rw [← h1,← h2,← h3] at q
  exact q

theorem keySmall (h k : ℕ) : 0 < selectKey h k ∧ selectKey h k < 2^40 := by
  have a := fetch_lt h 12 (k%2)
  have b := fetch_lt h 12 (2+k/2%2)
  have c := fetch_lt h 12 (4+k/4)
  unfold selectKey
  omega

theorem key_read {w : Wire} {i k t : ℕ} (hi : i<w.n) (a : live w i = true) (hk : k<8)
    (test : bits (signal w) 40 &&& (t ^^^ wholeKey w k) = 0) :
    atN (get 168 t i) 40 0 = selectKey (get 168 w.t i) k := by
  have g : Fits 168 w.n (fun j => selectKey (get 168 w.t j) k) := fun j _ =>
    lt_trans (keySmall _ _).2 (by decide : (2:ℕ)^40<2^168)
  have p := congrArg (fun x => get 168 x i) test
  change get 168 (_ &&& _) _ = get 168 0 i at p
  rw [get_and,move_active hi a _ (by decide),get_xor,wholeKey_eq w hk,get_pack g _ hi] at p
  rw [Nat.and_comm,Nat.and_two_pow_sub_one_eq_mod,Nat.xor_mod_two_pow,
    Nat.mod_eq_of_lt (keySmall _ _).2,show get 168 0 i = 0 by rw [get,fetch,Nat.zero_div,Nat.zero_mod]] at p
  have r := congrArg (fun z => z ^^^ selectKey (get 168 w.t i) k) p
  change (_ ^^^ _ ^^^ _) = (0 ^^^ _) at r
  rw [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero,Nat.zero_xor] at r
  rw [fetch,pow_zero,Nat.div_one]
  exact r

theorem fan_slot {p : TP} {w : Wire} {i k : ℕ} (hi : i<w.n) (a : live w i = true) (hk : k<8)
    (test : bits (signal w) 40 &&& (fan p w k ^^^ wholeKey w k) = 0) :
    ∃ r, atN (get 168 p.values r) 40 0 = selectKey (get 168 w.t i) k ∧
       get 168 (readU w.n (traffic w) (fan p w) k) i = get 168 p.values r >>> 104 := by
  have h := key_read hi a hk test
  rw [price_at hi a]
  have z : get 168 (fan p w k) i = get 168 (fifo p w) (w.n*k+i) := get_sub _ _ _ _ _ hi
  rw [z] at h ⊢
  rcases transport_sound w.sw 8192 64 p.values (w.n*k+i) with v|⟨r,v⟩
  · change get 168 (fifo p w) _ = 0 at v
    rw [v,fetch,Nat.zero_div,Nat.zero_mod] at h
    exact ((keySmall _ _).1.ne h).elim
  change get 168 (fifo p w) _ = get 168 p.values r at v
  rw [v] at h ⊢
  exact ⟨r,h,rfl⟩
end
end T31.One.Lane
