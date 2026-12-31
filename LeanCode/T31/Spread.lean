module
meta import T31Reader
public import T31.End

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 800000
set_option maxRecDepth 8192

namespace T31.Search
def Blank (m i : Nat) : Prop := ∀ j, j < 32 → m.testBit (32*i+j) = false

theorem ones_mask (w : Nat) : Nat.mul (ones31 w) 4294967295 = 2^(32*w)-1 := by
  change ones31 w * 4294967295 = _
  have := oneHigh w
  omega

theorem inWidth {w i : Nat} (hi : i < w) :
    Live (Nat.mul (ones31 w) 4294967295) i := by
  intro j hj
  rw [ones_mask,Nat.testBit_two_pow_sub_one]
  exact decide_eq_true (by omega)

theorem inside {w i : Nat} (h : Live (Nat.mul (ones31 w) 4294967295) i) : i < w := by
  have hh := h 0 (by decide)
  rw [ones_mask,Nat.testBit_two_pow_sub_one] at hh
  have := of_decide_eq_true hh
  omega

theorem powerStride (n : Nat) : Nat.shiftLeft 32 n = 32 * 2^n :=
  Nat.shiftLeft_eq 32 n

-- No bit can be copied farther than 2^n - 1 slots in n passes.
theorem sourceBit (s : State31) (a n i j : Nat) (hj : j < 32)
    (hi : (fill31 s a n).active.testBit (32*i+j) = true) :
    ∃ k, k ≤ i ∧ i < k + 2^n ∧ s.active.testBit (32*k+j) = true := by
  induction n generalizing i with
  | zero => exact ⟨i,Nat.le_refl _,by omega,hi⟩
  | succ n ih =>
    let r := fill31 s a n
    change (copied r.active a (Nat.shiftLeft 32 n) r.active).testBit _ = true at hi
    rw [copied,powerStride,Nat.testBit_or,Bool.or_eq_true] at hi
    rw [Nat.pow_succ]
    rcases hi with old|new
    · obtain ⟨k,le,lt,e⟩ := ih i old
      exact ⟨k,le,by omega,e⟩
    · simp only [Nat.testBit_and,Bool.and_eq_true,Nat.testBit_shiftLeft,decide_eq_true_eq] at new
      obtain ⟨_,ge,shift⟩ := new
      rw [show 32*i+j-32*2^n = 32*(i-2^n)+j by omega] at shift
      obtain ⟨k,le,lt,e⟩ := ih _ shift
      exact ⟨k,by omega,by omega,e⟩

theorem stableOne {s : State31} {i : Nat} (p : Move31) (hi : Live s.active i) :
    Live (spread31 s p).active i ∧ Same s i (spread31 s p) i := by
  constructor
  · intro j hj
    change (copied s.active p.mask p.distance s.active).testBit _ = true
    simp [copied,hi _ hj]
  · intro c j hj
    rw [fill_col]
    simp [copied,hi _ hj]

theorem copyBit {a x m k j d : Nat} (hd : d ≤ k)
    (all : a.testBit (32*k+j) = true) (blank : m.testBit (32*k+j) = false) :
    (copied m a (32*d) x).testBit (32*k+j) =
      (x.testBit (32*k+j) || x.testBit (32*(k-d)+j)) := by
  simp only [copied,Nat.testBit_or,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_shiftLeft]
  rw [all,blank,decide_eq_true (show 32*k+j ≥ 32*d by omega),
    show 32*k+j-32*d = 32*(k-d)+j by omega]
  rfl

theorem spread_clean {s : State31} (h : Clean s) (a n : Nat) : Clean (fill31 s a n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    let r := fill31 s a n
    let p : Move31 := ⟨a,Nat.shiftLeft 32 n⟩
    change Clean (spread31 r p)
    intro c
    rw [fill_col]
    change Supported (copied r.active p.mask p.distance r.active) _
    intro b hb
    have old := ih c b
    have shifted := ih c (b-p.distance)
    change r.active.testBit _ = false → (col r _).testBit _ = false at old shifted
    simp only [copied,Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftLeft] at hb ⊢
    grind

theorem copyRange {s : State31} (clean : Clean s) {a i k : Nat} (n : Nat) (hi : Live s.active i)
    (le : i ≤ k) (close : k < i + 2^n)
    (between : ∀ z, i < z → z ≤ k → Blank s.active z)
    (all : ∀ z, i ≤ z → z ≤ k → Live a z) :
    Live (fill31 s a n).active k ∧ Same s i (fill31 s a n) k := by
  induction n generalizing k with
  | zero =>
    have : k = i := by omega
    subst k
    exact ⟨hi,fun _ _ _ => rfl⟩
  | succ n ih =>
    let r := fill31 s a n
    let p : Move31 := ⟨a,Nat.shiftLeft 32 n⟩
    change Live (spread31 r p).active k ∧ Same s i (spread31 r p) k
    by_cases small : k < i + 2^n
    · obtain ⟨live,same⟩ := ih le small between all
      obtain ⟨live',same'⟩ := stableOne (s:=r) p live
      exact ⟨live',fun c j hj => (same c j hj).trans (same' c j hj)⟩
    rw [Nat.pow_succ] at close
    have blank : Blank r.active k := by
      intro j hj
      cases h : r.active.testBit (32*k+j) with
      | false => rfl
      | true =>
        obtain ⟨z,left,right,hz⟩ := sourceBit s a n k j hj h
        rw [between _ (by omega) left _ hj] at hz
        contradiction
    have hd : 2^n ≤ k := by omega
    obtain ⟨live,same⟩ := ih (k:=k-2^n) (by omega) (by omega)
      (fun z hz h => between z hz (by omega)) (fun z hz h => all z hz (by omega))
    have cl : Clean r := spread_clean clean a n
    constructor
    · intro j hj
      change (copied r.active a (Nat.shiftLeft 32 n) r.active).testBit _ = true
      rw [powerStride,copyBit hd (all _ le (Nat.le_refl _) j hj) (blank j hj)]
      rw [Bool.or_eq_true]
      exact .inr (live j hj)
    · intro c j hj
      rw [fill_col]
      change _ = (copied r.active a (Nat.shiftLeft 32 n) (col r c)).testBit _
      rw [powerStride,copyBit hd (all _ le (Nat.le_refl _) j hj) (blank j hj),
        cl c _ (blank j hj),Bool.false_or]
      exact same c j hj

-- No bound on the untrusted replication count is needed. A live target
-- with no intervening starts already certifies reachability from the anchor.
theorem sameRun {s : State31} (clean : Clean s) {w n i k : Nat} (hi : Live s.active i)
    (le : i ≤ k) (kw : k < w)
    (between : ∀ z, i < z → z ≤ k → Blank s.active z)
    (done : (fill31 s (Nat.mul (ones31 w) 4294967295) n).active =
      Nat.mul (ones31 w) 4294967295) :
    Same s i (fill31 s (Nat.mul (ones31 w) 4294967295) n) k := by
  have live := inWidth kw
  rw [← done] at live
  obtain ⟨z,left,right,src⟩ := sourceBit s _ n k 0 (by decide) (live 0 (by decide))
  have zi : z ≤ i := by
    by_cases q : i < z
    · rw [between _ q left 0 (by decide)] at src
      contradiction
    · omega
  exact (copyRange clean n hi le (by omega) between (fun _ _ l => inWidth (by omega))).2

end T31.Search
