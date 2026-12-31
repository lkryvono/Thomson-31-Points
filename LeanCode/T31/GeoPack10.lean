module
public import T31.NodeJoint10
public import T31.NodeRetry10
public import T31.GeoNodes10
@[expose] public section
/-! # Reading the words of a universal block
Every table is a `cube`, `plane` or `line` of its own lanes; comparison of two tables lane by lane. -/
namespace T31.Node
open T31.One Lane Finset Cert
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option linter.all false
set_option exponentiation.threshold 60000

theorem tight_cut {w s n x : ℕ} (h : Tight w (s*n) x) : Tight (w*s) n x := by
  unfold Tight at *;rwa [pow_mul,← pow_mul (2^w)]
theorem tight_get (w s x i : ℕ) : Tight w s (get (w*s) x i) := by
  unfold Tight;rw [← pow_mul];exact get_lt ..

theorem cube_get {x : ℕ} (h : Tight 64 729 x) : x = cube (fun i j k => get 64 x (81*i+9*j+k)) := by
  unfold cube plane line
  refine (pack_get (tight_cut (s := 81) (n := 9) h)).symm.trans (pack_eq fun i hi => ?_)
  refine (pack_get (tight_cut (s := 9) (n := 9) (tight_get 64 81 x i))).symm.trans (pack_eq fun j hj => ?_)
  have t := tight_get 64 9 (get (64*81) x i) j
  refine (pack_get (tight_cut (s := 1) (n := 9) (by simpa using t))).symm.trans (pack_eq fun k hk => ?_)
  rw [mul_one]
  change get 64 (atN (get (64*81) x i) (64*9) j) k = _
  rw [get_sub _ _ _ _ _ hk]
  change get 64 (atN x (64*81) i) (9*j+k) = _
  rw [get_sub _ _ _ _ _ (by omega),← add_assoc]

theorem masked_rows {w n m x : ℕ} (hw : 0<w) (hm : m < 2^w) (h : included9 x (rep w n * m) = true) :
    x = pack w n (get w x) ∧ ∀ i, i<n → included9 (get w x i) m = true := by
  have E : (rep w n * m) &&& x = x := Nat.eq_of_beq_eq_true h
  rw [rep_mul hw] at E
  have f : Fits w n (fun _ => m) := fun _ _ => hm
  have t : Tight w n x := by
    have := lt_of_le_of_lt (Nat.and_le_left (m := x)) (tight_pack f)
    rwa [E] at this
  refine ⟨(pack_get t).symm,fun i hi => ?_⟩
  have r := congrArg (fun z => get w z i) E
  rw [get_and,get_pack f i hi] at r
  exact Nat.beq_eq.mpr r

theorem masked_lt {b x : ℕ} (h : included9 x (2^b-1) = true) : x < 2^b := by
  have E : (2^b-1) &&& x = x := Nat.eq_of_beq_eq_true h
  have := Nat.and_le_left (n := 2^b-1) (m := x)
  rw [E] at this
  exact this.trans_lt (Nat.sub_lt (by positivity) (by decide))

theorem get_low {s x i : ℕ} (hs : 0<s) (h : get (64*s) x i < 2^64) : get (64*s) x i = get 64 x (s*i) := by
  have := get_sub 64 x s i 0 hs
  rw [add_zero,get0] at this
  rw [← this];exact (Nat.mod_eq_of_lt h).symm

theorem line_get {s b x : ℕ} (hs : 0<s) (hb : b ≤ 64) (h : included9 x (rep (64*s) 9 * (2^b-1)) = true) :
    x = line s (fun i => get 64 x (s*i)) ∧ ∀ i, i<9 → get 64 x (s*i) < 2^b := by
  have b64 : (2:ℕ)^b ≤ 2^64 := Nat.pow_le_pow_right (by decide) hb
  have bs : (2:ℕ)^64 ≤ 2^(64*s) := Nat.pow_le_pow_right (by decide) (by omega)
  have p : 0 < (2:ℕ)^b := by positivity
  obtain ⟨a,c⟩ := masked_rows (by omega) (by omega) h
  have e : ∀ i, i<9 → get (64*s) x i = get 64 x (s*i) := fun i hi =>
    get_low hs ((masked_lt (c i hi)).trans_le b64)
  exact ⟨a.trans (pack_eq e),fun i hi => e i hi ▸ masked_lt (c i hi)⟩

theorem plane_get {s t b x : ℕ} (ht : 0<t) (hs : 9*t ≤ s) (hb : b ≤ 64)
    (h : included9 x (rep (64*s) 9 * (rep (64*t) 9 * (2^b-1))) = true) :
    x = plane s t (fun i j => get 64 x (s*i+t*j)) ∧ ∀ i j, i<9 → j<9 → get 64 x (s*i+t*j) < 2^b := by
  have b64 : (2:ℕ)^b ≤ 2^(64*t) := Nat.pow_le_pow_right (by decide) (by omega)
  have p : 0 < (2:ℕ)^b := by positivity
  have m : rep (64*t) 9 * (2^b-1) < 2^(64*s) := by
    rw [rep_mul (by omega)]
    have := tight_pack (w := 64*t) (n := 9) (f := fun _ => 2^b-1) (fun _ _ => by dsimp only;omega)
    unfold Tight at this
    rw [← pow_mul] at this
    exact this.trans_le (Nat.pow_le_pow_right (by decide) (by rw [mul_assoc];exact Nat.mul_le_mul_left _ (by omega)))
  obtain ⟨a,c⟩ := masked_rows (by omega) m h
  have q : ∀ i j, i<9 → j<9 → get 64 (get (64*s) x i) (t*j) = get 64 x (s*i+t*j) := fun i j hi hj =>
    get_sub 64 x s i (t*j) (by have := Nat.mul_le_mul_left t (show j ≤ 8 by omega);omega)
  constructor
  · change x = pack (64*s) 9 (fun i => pack (64*t) 9 (fun j => get 64 x (s*i+t*j)))
    refine a.trans (pack_eq fun i hi => ?_)
    exact (line_get ht hb (c i hi)).1.trans (pack_eq fun j hj => q i j hi hj)
  · intro i j hi hj
    rw [← q i j hi hj];exact (line_get ht hb (c i hi)).2 j hj

/-! ## comparison -/
def P9 (x b : ℕ) (f : ℕ → ℕ) : Prop := x = pack 64 729 f ∧ Fits b 729 f

theorem p9_mask {x b : ℕ} (hb : b ≤ 64) (h : included9 x (Nat.mul Node10.o729 (Nat.pred (Nat.pow 2 b))) = true) :
    P9 x b (get 64 x) := by
  have r : Node10.o729 = rep 64 729 := by decide +kernel
  have p : 0 < (2:ℕ)^b := by positivity
  have b64 : (2:ℕ)^b ≤ 2^64 := Nat.pow_le_pow_right (by decide) hb
  have h' : included9 x (rep 64 729 * (2^b-1)) = true := by rw [← r];exact h
  obtain ⟨a,c⟩ := masked_rows (by decide) (by omega) h'
  exact ⟨a,fun i hi => masked_lt (c i hi)⟩

theorem P9.tight {x b : ℕ} {f : ℕ → ℕ} (h : P9 x b f) (hb : b ≤ 64) : Tight 64 729 x := by
  rw [h.1];exact tight_pack (fits_to h.2 hb)
theorem P9.at {x b : ℕ} {f : ℕ → ℕ} (h : P9 x b f) (hb : b ≤ 64) {n : ℕ} (hn : n<729) : get 64 x n = f n := by
  rw [h.1];exact get_pack (fits_to h.2 hb) n hn

theorem P9.add {x y b : ℕ} {f g : ℕ → ℕ} (h : P9 x b f) (k : P9 y b g) : P9 (Nat.add x y) (b+1) (fun n => f n + g n) := by
  refine ⟨?_,fun n hn => ?_⟩
  · rw [h.1,k.1];exact pack_add ..
  · have := h.2 n hn;have := k.2 n hn;dsimp only;rw [pow_succ];omega

theorem P9.mul {x b : ℕ} {f : ℕ → ℕ} (h : P9 x b f) (c : ℕ) : P9 (Nat.mul x (Nat.pow 2 c)) (b+c) (fun n => f n * 2^c) := by
  refine ⟨?_,fun n hn => ?_⟩
  · rw [h.1];exact pack_mul ..
  · dsimp only;rw [pow_add];exact Nat.mul_lt_mul_of_pos_right (h.2 n hn) (by positivity)

theorem P9.weak {x b c : ℕ} {f : ℕ → ℕ} (h : P9 x b f) (k : b ≤ c) : P9 x c f := ⟨h.1,fits_to h.2 k⟩

/-- lanes moved up by `s` places -/
theorem P9.shl {x b s : ℕ} {f : ℕ → ℕ} (h : P9 x b f) (hb : b ≤ 64) (hs : s ≤ 729) (t : x < 2^(64*(729-s))) :
    P9 (Nat.shiftLeft x (Nat.mul 64 s)) b (fun n => if s ≤ n then f (n-s) else 0) := by
  have T : Tight 64 729 (x <<< (64*s)) := by
    unfold Tight
    rw [Nat.shiftLeft_eq,← pow_mul]
    refine (Nat.mul_lt_mul_of_pos_right t (by positivity)).trans_eq ?_
    rw [← pow_add];congr 1;omega
  refine ⟨?_,fun n hn => ?_⟩
  · refine (pack_get T).symm.trans (pack_eq fun n hn => ?_)
    rw [get_sl]
    split
    · exact h.at hb (by omega)
    · rfl
  · dsimp only
    split
    · exact h.2 _ (by omega)
    · positivity

def ge729 (x y : ℕ) : Bool := Nat.beq (Nat.land (Nat.sub (Nat.add x Node10.h729) y) Node10.h729) Node10.h729

theorem ge729_ok {x y : ℕ} {f g : ℕ → ℕ} (a : P9 x 63 f) (b : P9 y 63 g) (h : ge729 x y = true) :
    ∀ n, n<729 → g n ≤ f n := by
  intro n hn
  have H : Node10.h729 = pack 64 729 (fun _ => 2^63) := by
    rw [← rep_mul (by decide)];decide +kernel
  have E : ((x+Node10.h729)-y) &&& Node10.h729 = Node10.h729 := Nat.eq_of_beq_eq_true h
  have e : (x+Node10.h729)-y = pack 64 729 (fun i => f i + 2^63 - g i) := by
    rw [a.1,b.1,H,pack_add,pack_sub fun i hi => (b.2 i hi).le.trans (Nat.le_add_left ..)]
  have F : Fits 64 729 (fun i => f i + 2^63 - g i) := by
    intro i hi;have := a.2 i hi;dsimp only;omega
  rw [e] at E
  have r := congrArg (fun z => (get 64 z n).testBit 63) E
  simp only [get_and,Nat.testBit_and] at r
  rw [get_pack F n hn] at r
  have hb : (get 64 Node10.h729 n).testBit 63 = true := by
    rw [H,get_pack (fun _ _ => by decide) n hn];decide
  rw [hb,Bool.and_true] at r
  have z := Nat.ge_two_pow_of_testBit r
  have := b.2 n hn
  omega

end
end T31.Node
