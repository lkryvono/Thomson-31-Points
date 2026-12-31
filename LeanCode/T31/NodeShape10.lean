module
public import T31.NodeSpread10
public import T31.Block4
@[expose] public section
namespace T31.Node
open T31.One Lane Finset
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 600
variable {x y w n b i : ℕ} {f g : ℕ → ℕ}

def Width10 (w n b x : ℕ) := Tight w n x ∧ Fits b n (get w x)

theorem width10 {v : ℕ} (u : b ≤ w) (a : 0<w)
    (M : v = rep w n * (2^b-1)) (h : included9 x v = true) :
    Width10 w n b x := by
  have E : v &&& x = x := Nat.eq_of_beq_eq_true h
  rw [M,rep_mul a] at E
  have v0 : Fits w n (fun _ => 2^b-1) := fun _ _ =>
    lt_of_lt_of_le (Nat.sub_lt (by positivity) (by decide)) (Nat.pow_le_pow_right (by decide) u)
  constructor
  · have := lt_of_le_of_lt (Nat.and_le_left (m:=x)) (tight_pack v0)
    rwa [E] at this
  intro i hi
  have r := congrArg (fun z => get w z i) E
  rw [get_and,get_pack v0 i hi] at r
  have p := Nat.and_le_left (n:=2^b-1) (m:=get w x i)
  rw [r] at p
  exact p.trans_lt (Nat.sub_lt (by positivity) (by decide))

theorem width_parts {v : ℕ} (h : included9 (x ||| y) v = true) :
    included9 x v = true ∧ included9 y v = true := by
  have e : v &&& (x ||| y) = (x ||| y) := Nat.eq_of_beq_eq_true h
  constructor
  · apply Nat.beq_eq.mpr
    change v &&& x = x
    apply Nat.eq_of_testBit_eq;intro i
    by_cases q : x.testBit i=true
    · simp [Nat.testBit_and,q,included9_ok (i:=i) h (by simp [q])]
    simp [q]
  apply Nat.beq_eq.mpr
  change v &&& y = y
  apply Nat.eq_of_testBit_eq;intro i
  by_cases q : y.testBit i=true
  · simp [Nat.testBit_and,q,included9_ok (i:=i) h (by simp [q])]
  simp [q]

theorem width32 {s : ℕ} (hs : 0<s) (M : y = rep (64*s) 9 * (2^32-1))
    (h : included9 x y = true) :
    Base10 s x (get (64*s) x) ∧ Fits 32 9 (get (64*s) x) := by
  have v := width10 (by omega) (by omega) M h
  exact ⟨⟨(pack_get v.1).symm,fits_to v.2 (by decide)⟩,v.2⟩

theorem eq10 (t : 64 ≤ w) (u : Fits 32 9 f) (p : Fits 64 9 g)
    {c : ℕ} (small : c ≤ 2^32)
    (eq : pack w 9 f + c*rep w 9 = pack w 9 g) (i : ℕ) (hi : i<9) :
    f i+c = g i := by
  rw [Nat.mul_comm c,rep_mul (by omega),pack_add] at eq
  have a : Fits 64 9 (fun j => f j+c) := by
    intro j hj
    have := u j hj
    change f j+c < 2^64
    omega
  have q := congrArg (fun z => get w z i) eq
  rw [get_pack (fits_to a t) i hi,get_pack (fits_to p t) i hi] at q
  exact q

theorem ge10 {v : ℕ} (a : Fits 575 9 f) (b : Fits 575 9 g)
    (u : Node10.geW (pack 576 9 f) (pack 576 9 g) v = true)
    (h : v.testBit (576*i+575)=true) (p : i<9) : g i ≤ f i := by
  have t : Node10.h9w = rep 576 9 * 2^575 := by decide +kernel
  rw [rep_mul (by decide)] at t
  change included9 v ((pack 576 9 f ||| Node10.h9w) - pack 576 9 g) = true at u
  have q := included9_ok u h
  have F : Fits 576 9 (fun _ => 2^575) := by intro j _;dsimp;decide
  have r : pack 576 9 f ||| Node10.h9w = pack 576 9 (fun j => f j + 2^575) := by
    rw [t,Lane.Block.pack_or (fits_to a (by decide : 575 ≤ 576)) F]
    exact pack_eq fun j h => Nat.or_two_pow_eq_add_of_lt (a j h)
  rw [r,pack_sub (show ∀ j, j<9 → g j ≤ f j + 2^575 from
    fun j h => (b j h).le.trans (Nat.le_add_left ..))] at q
  let k := fun j => f j + 2^575-g j
  have e : Fits 576 9 k := by
    intro j h
    have := a j h
    unfold k
    omega
  have l := get_bit 576 (pack 576 9 k) i 575
  rw [get_pack e i p,decide_eq_true (by decide : 575<576),Bool.true_and,q] at l
  have z := Nat.ge_two_pow_of_testBit l
  unfold k at z
  omega

end
end T31.Node
