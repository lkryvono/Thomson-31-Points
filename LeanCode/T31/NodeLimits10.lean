module
public import T31.NodeTail10
@[expose] public section
namespace T31.Node.Record
open T31.One Lane Lane.Form Cert Node10 T31.Face Est Lane.Fix
noncomputable section
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
set_option exponentiation.threshold 620

def large (r n k : ℕ) :=
  included9 (Node10.fld r n) (Nat.mul o1 (2^k-1))
def minOK (r n p : ℕ) :=
  Nat.ble (off r n) p && geW (s9 (Node10.fld r n)) (Nat.mul o9 (off r n)) h9w
def hopOK (r n : ℕ) :=
  Nat.ble (step r n) 536870912 && every (fun i =>
    Nat.ble (wrd (Node10.fld r n) (i+1)) (Nat.add (wrd (Node10.fld r n) i) (step r n)) &&
    Nat.ble (wrd (Node10.fld r n) i) (Nat.add (wrd (Node10.fld r n) (i+1)) (step r n))) 8
def basic (r : ℕ) := large r 0 58 && large r 1 58 && large r 2 30 && large r 3 30 &&
    large r 4 29 && large r 5 29 && large r 6 29 && large r 7 29
def bareOK (r : ℕ) :=
  Nat.beq (Node10.fld r 2) (Nat.mul o1 536870912) && Nat.beq (Node10.fld r 3) (Nat.mul o1 536870912) &&
  Nat.beq (Node10.fld r 4) (Nat.mul o1 268435456) && Nat.beq (Node10.fld r 5) (Nat.mul o1 268435456)
def limitOK (r : ℕ) := basic r &&
    minOK r 2 536870912 && minOK r 3 536870912 && minOK r 4 268435456 &&
    minOK r 5 268435456 && hopOK r 4 && hopOK r 5

variable {r n k l p : ℕ}
theorem small (h : large r n k = true) (b : k≤64) : Fits k 9 (val r n) := by
  have K : Nat.mul o1 (2^k-1) = rep 64 9 * (2^k-1) := by rw [o1rep];rfl
  exact (width10 b (by decide) K h).2
theorem h9hit : ∀ i : Fin 9, h9w.testBit (576*i.val+575)=true := by decide +kernel
theorem min_ok (h : large r n k = true) (b : k≤63) (L : minOK r n p = true)
    (u : p < 2^32) : Bounded r n p (2^k) := by
  obtain ⟨le,t⟩ := Bool.and_eq_true_iff.mp L
  have e : off r n ≤ p := Nat.ble_eq.mp le
  have g : Fits k 9 (val r n) := small h (by omega)
  have f := s9_ok (fld10 r n) (fits_to g b)
  change geW (s9 (Node10.fld r n)) (o9 * off r n) h9w = true at t
  rw [f.1,o9rep,rep_mul (by decide)] at t
  have m : Fits 575 9 (fun _ => off r n) := fun _ _ => e.trans_lt (u.trans_le (by decide))
  exact ⟨e,fun i hi => ge10 (fits_to g (by omega)) m t (h9hit ⟨i,hi⟩) hi,
    fun i hi => (Nat.sub_le ..).trans (g i hi).le⟩

theorem baseOK (h : basic r = true) : ∀ i, i<8 → Fits 63 9 (val r i) := by
  simp only [basic,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩,g⟩,k⟩ := h
  intro i hi
  interval_cases i
  · exact fits_to (small a (by decide)) (by decide)
  · exact fits_to (small b (by decide)) (by decide)
  · exact fits_to (small c (by decide)) (by decide)
  · exact fits_to (small d (by decide)) (by decide)
  · exact fits_to (small e (by decide)) (by decide)
  · exact fits_to (small f (by decide)) (by decide)
  · exact fits_to (small g (by decide)) (by decide)
  · exact fits_to (small k (by decide)) (by decide)
theorem bare_ok (h : bareOK r = true) : Bare r := by
  have val_const {i c n : ℕ} (u : i<9) (j : c<2^64) (t : Node10.fld r n = Nat.mul o1 c) :
      val r n i = c := by
    change Node10.fld r n = o1*c at t
    rw [val,t,o1rep,rep_mul (by decide),get_pack (show Fits 64 9 (fun _ => c) from fun _ _ => j) i u]
  simp only [bareOK,Bool.and_eq_true,Nat.beq_eq] at h
  obtain ⟨⟨⟨a,b⟩,c⟩,d⟩ := h
  intro i hi
  exact ⟨val_const hi (by decide) a,val_const hi (by decide) b,
    val_const hi (by decide) c,val_const hi (by decide) d⟩

structure StepOK (r n : ℕ) : Prop where
  bound : step r n ≤ 2*2^28
  up : ∀ i, i<8 → val r n (i+1) ≤ val r n i + step r n
  dn : ∀ i, i<8 → val r n i ≤ val r n (i+1) + step r n

theorem hop_ok (h : hopOK r n = true) : StepOK r n := by
  obtain ⟨l,u⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨Nat.ble_eq.mp l,?_,?_⟩
  · intro i hi
    have := Nat.ble_eq.mp (Bool.and_eq_true_iff.mp (forall_ok u i hi)).1
    rw [wrd10,wrd10] at this
    exact this
  intro i hi
  have := Nat.ble_eq.mp (Bool.and_eq_true_iff.mp (forall_ok u i hi)).2
  rw [wrd10,wrd10] at this
  exact this

theorem limits (h : limitOK r = true) (rev odd : Bool) : Limits r (way rev odd) := by
  simp only [limitOK,basic,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩,g⟩,k⟩,A⟩,B⟩,C⟩,D⟩,Y⟩,Z⟩ := h
  have h0 := small a (by decide)
  have h1 := small b (by decide)
  have h2 := min_ok c (by decide) A (by decide)
  have h3 := min_ok d (by decide) B (by decide)
  have h4 := min_ok e (by decide) C (by decide)
  have h5 := min_ok f (by decide) D (by decide)
  have h6 := small g (by decide)
  have h7 := small k (by decide)
  have L := hop_ok Y
  have R := hop_ok Z
  have w (i : ℕ) (u : i<9) := (h6 i u).le
  have t (i : ℕ) (u : i<9) := (h7 i u).le
  cases rev <;> cases odd
  · exact ⟨fun i u => (h0 i u).le,w,t,h3,h2,h4,L.bound,L.up,L.dn⟩
  · exact ⟨fun i u => (h0 i u).le,w,t,h2,h3,h4,L.bound,L.up,L.dn⟩
  · exact ⟨fun i u => (h1 i u).le,w,t,h2,h3,h5,R.bound,R.up,R.dn⟩
  · exact ⟨fun i u => (h1 i u).le,w,t,h3,h2,h5,R.bound,R.up,R.dn⟩
end
end T31.Node.Record
