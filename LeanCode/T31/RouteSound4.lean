module
public import T31.Certificates.Raw.Raw4

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One
open Cert
noncomputable section

def InRange (x : ℕ → ℝ) (s : ℝ) (i : ℕ) :=
  x (atN i 12 0) ≤ s ∧ s ≤ x (atN i 12 1) ∧ i<2^24 ∧ atN i 12 0 ≤ atN i 12 1
theorem in_make {x : ℕ → ℝ} {s : ℝ} {a b : ℕ} (u : a < 4096) (v : b < 4096) :
    InRange x s (a+4096*b) ↔ x a ≤ s ∧ s ≤ x b ∧ a≤b := by
  have ok : a+4096*b < 2^24 := by omega
  have t : 2^12=(4096:ℕ) := by decide
  simp only [InRange,ok,true_and,fetch,pow_zero,pow_one,t,Nat.div_one,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt u,Nat.add_mul_div_left _ _ (by decide : 0<4096),Nat.div_eq_of_lt u,
    zero_add,Nat.mod_eq_of_lt v]

theorem divide_sound {x : ℕ → ℝ} {s : ℝ} {i : ℕ} {f : ℕ → ℕ → Bool} (h : InRange x s i)
    (test : divide i f = true) :
    ∃ a b, f a b = true ∧ (InRange x s a ∨ InRange x s b) := by
  unfold divide at test
  have h1 := unbind test
  have h2 := unbind h1
  have h3 := unbind h2
  have h4 := unbind h3
  have h5 := unbind h4
  simp only [Bool.and_eq_true,Nat.blt_eq] at h5
  obtain ⟨⟨l,r⟩,ok⟩ := h5
  have v : atN i 12 1 < 4096 := fetch_lt _ _ _
  have t := r.trans v
  generalize hm : (bif _ then _ else _) = m at t l r ok
  refine ⟨_,_,ok,?_⟩
  change InRange x s (m+4096*atN i 12 1) ∨ InRange x s (atN i 12 0+4096*m)
  rw [in_make t v,in_make (l.trans t) t]
  rcases le_total s (x m) with q|q
  · exact Or.inr ⟨h.1,q,l.le⟩
  exact Or.inl ⟨q,h.2.1,r.le⟩

def EndTest (p : TP) (w : Wire) (j a b c : ℕ) :=
  j<w.n ∧ (bif Nat.testBit w.exc (168*j) then terminal13 p j a b c
    else Nat.beq (atN (atN w.t 168 j) 72 0) (a+16777216*b+281474976710656*c)) = true

def Reached (p : TP) (w : Wire) (x : ℕ → ℝ) (u v t : ℝ) :=
  ∃ j a b c, EndTest p w j a b c ∧ InRange x u a ∧ InRange x v b ∧ InRange x t c

theorem or_cond {t a b : Bool} (h : (bif t then a else b) = true) : a = true ∨ b = true := by cases t; exact Or.inr h; exact Or.inl h

theorem cover4_sound {p : TP} {w : Wire} {n i a b c : ℕ} {x : ℕ → ℝ} {u v t : ℝ}
    (pass : cover4 p w n i a b c = true)
    (ha : InRange x u a) (hb : InRange x v b) (hc : InRange x t c) :
    Reached p w x u v t := by
  induction n generalizing i a b c with
  | zero => simp [cover4] at pass
  | succ n ih =>
    rw [cover4] at pass
    have h1 := unbind pass
    have h2 := unbind h1
    have h3 := unbind h2
    rcases or_cond h3 with h3|h3
    · obtain ⟨j,ok⟩ := Bool.and_eq_true_iff.mp h3
      exact ⟨_,a,b,c,⟨Nat.blt_eq.mp j,ok⟩,ha,hb,hc⟩
    have h4 := unbind h3
    rcases or_cond h4 with h4|h4
    · obtain ⟨l,r,ok,h|h⟩ := divide_sound ha h4
      · exact ih (Bool.and_eq_true_iff.mp ok).1 h hb hc
      exact ih (Bool.and_eq_true_iff.mp ok).2 h hb hc
    rcases or_cond h4 with h4|h4
    · obtain ⟨l,r,ok,h|h⟩ := divide_sound hb h4
      · exact ih (Bool.and_eq_true_iff.mp ok).1 ha h hc
      exact ih (Bool.and_eq_true_iff.mp ok).2 ha h hc
    obtain ⟨l,r,ok,h|h⟩ := divide_sound hc h4
    · exact ih (Bool.and_eq_true_iff.mp ok).1 ha hb h
    exact ih (Bool.and_eq_true_iff.mp ok).2 ha hb h

theorem exists_paid {p : TP} {w : Wire} {test : TP → Bool} (k : paidCost p w test = true) :
    ∃ c, test {p with cost:=c} = true := by
  unfold paidCost at k
  have h := unbind k
  have g := unbind h
  exact ⟨_,(Bool.and_eq_true_iff.mp g).2⟩

theorem reach_route {p : TP} {w : Wire} {x : ℕ → ℝ} {u v t : ℝ} (pass : route4 p w = true)
    (ha : InRange x u (atN p.roots 24 0)) (hb : InRange x v (atN p.roots 24 1))
    (hc : InRange x t (atN p.roots 24 2)) : Reached p w x u v t :=
  cover4_sound (p:=p) (w:=w) (i:=0) (n:=56) pass ha hb hc

theorem walk4_sound {p : TP} {w : Wire} {x : ℕ → ℝ} {u v t : ℝ} (pass : walk4 p w = true)
    (ha : InRange x u (atN p.roots 24 0)) (hb : InRange x v (atN p.roots 24 1))
    (hc : InRange x t (atN p.roots 24 2)) :
    ∃ q : TP, q.goal = p.goal ∧ q.values = p.values ∧ q.refs = p.refs ∧
      wireOK q w = true ∧ Reached q w x u v t := by
  have k := (Bool.and_eq_true_iff.mp pass).2
  obtain ⟨c,r⟩ := exists_paid k
  obtain ⟨ok,s⟩ := Bool.and_eq_true_iff.mp r
  exact ⟨{p with cost:=c},rfl,rfl,rfl,ok,reach_route (p:={p with cost:=c}) s ha hb hc⟩
end
end T31.One
