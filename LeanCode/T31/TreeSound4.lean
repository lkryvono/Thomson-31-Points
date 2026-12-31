module
public import T31.TreeNet4
public import T31.Model

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 1400000
namespace Cert.Net
noncomputable section
/-- Use lengths multiplied by the fixed scale. -/
def Inside (b : Nat) (r : E → ℝ) :=
  ∀ i, (lo b i : ℝ) ≤ r i ∧ r i ≤ (hi b i : ℝ)

/-- The endpoints and both vertices opposite a geometric edge are unordered pairs. -/
def Carries (a b : Nat) (v : Equiv.Perm V) (m : Equiv.Perm E) :=
  ∀ i, same a b v i (m i) 0 = true ∧ same a b v i (m i) 2 = true

def Reaches (lib : List Stamp) (e : Nat) (r : E → ℝ) :=
  ∃ s ∈ lib, ∃ v : Equiv.Perm V, ∃ m : Equiv.Perm E,
    Carries e s.e v m ∧ Inside s.b (r ∘ m.symm)

theorem bind_ok {x : Nat} {f : Nat → Bool} (h : bindN x f = true) : f x = true := h
theorem test_ok {n : Nat} {f : Fin n → Bool} (h : test f = true) (i : Fin n) : f i = true :=
  List.all_eq_true.mp h i (List.mem_finRange _)

theorem split_sound {b i t x y : Nat} (ok : cuts b i t x y = true)
    {r : E → ℝ} (hb : Inside b r) : Inside x r ∨ Inside y r := by
  by_cases a : ∀ j : E, j.val = i → r j ≤ (t:ℝ)
  · left
    intro j
    have q := test_ok ok j
    simp only [Bool.and_eq_true,beq_iff_eq] at q
    rw [q.1.1.1,q.1.2]
    refine ⟨(hb j).1,?_⟩
    split
    · exact a j (by assumption)
    · exact (hb j).2
  push Not at a
  obtain ⟨k,hk,h⟩ := a
  right
  intro j
  have q := test_ok ok j
  simp only [Bool.and_eq_true,beq_iff_eq] at q
  rw [q.2,q.1.1.2]
  refine ⟨?_,(hb j).2⟩
  split
  · have eq : j.val = i := by assumption
    rw [Fin.ext (eq.trans hk.symm)]
    exact h.le
  · exact (hb j).1

theorem eqv {n : Nat} {f g : Fin n → Fin n} (h : test (fun i => g (f i) == i) = true) :
    ∃ p : Equiv.Perm (Fin n), ∀ i, p i = f i := by
  have l : Function.LeftInverse g f := fun i => beq_iff_eq.mp (test_ok h i)
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp l.injective),fun _ => rfl⟩

theorem link_sound {a b : Stamp} {p m : Nat} {h : Inv} (ok : link h a b p m = true)
    {r : E → ℝ} (hb : Inside a.b r) :
    ∃ v : Equiv.Perm V, ∃ w : Equiv.Perm E, Carries a.e b.e v w ∧ Inside b.b (r ∘ w.symm) := by
  obtain ⟨v0,v1⟩ := Bool.and_eq_true_iff.mp ok
  have q := test_ok v1
  simp only [Bool.and_eq_true,decide_eq_true_eq] at q
  obtain ⟨v,hv⟩ := eqv v0
  have h1 : Function.LeftInverse (readE (h p m).2) (readE m) :=
    fun i => beq_iff_eq.mp (q i).1.1.1.1
  let w := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp h1.injective)
  refine ⟨v,w,fun i => ?_,fun j => ?_⟩
  · rw [show ⇑v = readV p from funext hv]
    exact ⟨(q i).1.1.1.2,(q i).1.1.2⟩
  · obtain ⟨i,rfl⟩ := w.surjective j
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    have l : (lo b.b (w i) : ℝ) ≤ (lo a.b i : ℝ) := Nat.cast_le.mpr (q i).1.2
    have u : (hi a.b i : ℝ) ≤ (hi b.b (w i) : ℝ) := Nat.cast_le.mpr (q i).2
    exact ⟨l.trans (hb i).1,(hb i).2.trans u⟩
theorem same_trans {a b c : Nat} {v u : Equiv.Perm V} {i j k : E} {t : Nat}
    (l : same a b v i j t = true) (r : same b c u j k t = true) :
    same a c (v.trans u) i k t = true := by
  simp only [same,unordered,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,
    Equiv.trans_apply] at *
  rcases l with ⟨l1,l2⟩|⟨l1,l2⟩ <;> rw [l1,l2] <;> tauto

theorem down_ok {h : Inv} {lib : List Stamp} {e b : Nat} {t : Cut}
    (ok : down h lib e t b = true) {r : E → ℝ} (hb : Inside b r) : Reaches lib e r := by
  induction t generalizing b with
  | leaf i p m =>
    rw [down] at ok
    cases hm : lib[i]? with
    | none => simp [hm] at ok
    | some s =>
      rw [hm] at ok
      exact ⟨s,List.mem_of_getElem? hm,link_sound ok hb⟩
  | fork i t l u ih il =>
    rw [down] at ok
    have q := bind_ok (bind_ok ok)
    simp only [Bool.and_eq_true] at q
    rcases split_sound q.1.1 hb with hx|hy
    · exact ih q.1.2 hx
    · exact il q.2 hy

theorem cover_sound {h : Inv} {lib : List Stamp} {e goal : Nat} {ts : List (Nat × Cut)}
    (ok : proveAll h e goal lib ts = true) {r : E → ℝ} (hb : Inside goal r) :
    Reaches lib e r := by
  induction ts generalizing lib r with
  | nil =>
    cases lib with
    | nil => simp [proveAll] at ok
    | cons s lib =>
      simp only [proveAll,Bool.and_eq_true,beq_iff_eq] at ok
      refine ⟨s,List.mem_cons_self,Equiv.refl _,Equiv.refl _,?_,?_⟩
      · intro i
        simp [same,unordered,ok.1]
      · rw [ok.2]
        exact hb
  | cons a t ih =>
    obtain ⟨b,t0⟩ := a
    rw [proveAll,Bool.and_eq_true] at ok
    obtain ⟨s,hs,v,m,ca,inside⟩ := ih ok.2 hb
    rcases List.mem_cons.mp hs with eq|hs
    · subst s
      obtain ⟨y,hy,u,k,cb,g⟩ := down_ok ok.1 inside
      exact ⟨y,hy,v.trans u,m.trans k,fun i =>
        ⟨same_trans (ca i).1 (cb (m i)).1,same_trans (ca i).2 (cb (m i)).2⟩,g⟩
    exact ⟨s,hs,v,m,ca,inside⟩
end
end Cert.Net
