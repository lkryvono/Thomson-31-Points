module
public import T31.Orbit13
public import T31.Contract13

@[expose] public section
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
open T31 T31.Words
namespace G16.Orbit
noncomputable section
namespace Path
theorem phi_eq : phi = Words.Path.phi := by
  funext a b v n
  cases n <;> rfl
theorem check_eq : check = Words.Path.check := by
  funext a b v n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [check,Words.Path.check,phi_eq,ih]
    rfl
theorem attempt_eq : attempt = Words.Path.attempt := by
  funext a n b v u
  unfold attempt Words.Path.attempt
  rw [check_eq,phi_eq]
  rfl
theorem options_eq : options = Words.Path.options := by
  funext a n b v xs
  induction xs with
  | nil => rfl
  | cons p ps ih => rw [options,Words.Path.options,attempt_eq,ih]
theorem cyclic_eq : cyclic = Words.Path.cyclic := by
  unfold cyclic Words.Path.cyclic
  rw [options_eq]
  rfl
end Path
namespace Offer
def concrete (d : Offer) (xs ys : List Sample) : Trade := ⟨d.J,d.K,d.P,d.a,d.u,d.v,d.y,d.tax,xs,ys⟩
theorem parts {d : Offer} (ok : d.check = true) :
    Words.mix d.J d.K d.U (_root_.Speed.G.byRow d.P) d.a d.u d.v d.y d.tax = true ∧
    21*(_root_.Speed.mx (Words.point d.a d.z) d.y-_root_.Speed.mn (Words.point d.a d.z) d.y)
      ≤ 2*d.tax :=
  ⟨(Bool.and_eq_true _ _).mp ok |>.1,Nat.ble_eq.mp ((Bool.and_eq_true _ _).mp ok).2⟩
theorem narrow {d : Offer} (ok : d.check = true) : _root_.Speed.G.narrow 2304 d.U = true := by
  have t := (parts ok).1
  simp only [Words.mix,Bool.and_eq_true] at t
  exact t.1.1.2.1.2
theorem toTrade {d : Offer} (ok : d.check = true) {b i : ℕ} {xs ys : List Sample}
    (j : checked xs (mat d.J b i) = true) (k : checked ys (mat d.K b i) = true) :
    (d.concrete xs ys).check d.U d.z b i = true := by
  simp only [Trade.check,concrete,Bool.and_eq_true,Nat.ble_eq]
  exact ⟨⟨parts ok,j⟩,k⟩
end Offer
namespace Wheel
def ring (d : Wheel) (opts : ℕ → Path.Choices) (low : ℤ) (v : ℕ) : Ring :=
  ⟨d.n,d.M,d.V,d.Z,opts,d.bare,low,v⟩
theorem aligned_at {d : Wheel} {opts : ℕ → Path.Choices} (h : d.check opts = true)
    {b : ℕ} (u : b < 48) {p : ℕ × ℕ} (x : p ∈ opts b) {i : ℕ} (q : i<d.n+2) :
    (d.offer p.1 i).val.z = d.Z p.1 := by
  simp only [check,aligned,List.all_eq_true,List.mem_range,Bool.and_eq_true,Nat.beq_eq] at h
  exact h.1.2 b u p x i q
theorem sound {d : Wheel} {opts : ℕ → Path.Choices} (h : d.check opts = true)
    {v : ℕ} {low : ℤ} (q : 10*(v:ℤ)+low ≤ d.score) :
    (d.ring opts low v).check = true := by
  simp only [check,Path.cyclic_eq,Bool.and_eq_true,decide_eq_true_eq] at h
  simp only [Ring.check,Ring.fits,ring,Bool.and_eq_true,List.all_eq_true,List.mem_range]
  refine ⟨⟨h.1.1,?_⟩,decide_eq_true (q.trans h.2)⟩
  intro b _ p _ i _
  exact Offer.narrow (d.offer p.1 i).property
theorem approved {d : Wheel} (h : d.Valid)
    {v : ℕ} {low : ℤ} (q : 10*(v:ℤ)+low ≤ d.score) :
    ∃ opts, (d.ring opts low v).check = true := by
  obtain ⟨opts,e⟩ := h
  exact ⟨opts,sound e q⟩
end Wheel
end
end G16.Orbit

-- The local theorem audit includes private lemmas.
