module
public import T31.R6.Surface

@[expose] public section

namespace T31.Rims
open CaseGeometry Face Finset Assembly
noncomputable section
set_option maxHeartbeats 1300000
variable {Y : Config} {A : Faceted Y} {c : Label → ℕ} {i : Label} {v : ℕ → Label}

structure Good (cap a d : ℕ) (u : ℕ → ℕ) : Prop where
  small : ∀ t, u t < 5
  wrap : ∀ t, u (t%d) = u t
  spoke : ∀ t, 0 < a + u t
  rim : ∀ t, 0 < u t + u (t+1)
  rare : mark a + (∑ t ∈ range d, mark (u t)) ≤ cap

theorem Wheel.good {cap : ℕ} (w : Wheel A i v) (g : Ready31 A) (co : Coloring A c cap) :
    Good cap (c i) (deg A i) (fun n => c (v n)) := by
  refine ⟨fun _ => co.range _,fun t => congrArg c (w.wrap t),fun t => co.adj _ _ (w.edge t),?_,?_⟩
  · intro t
    rw [← w.next]
    exact co.adj _ _ (g.sphere.rev (step g (w.edge t)).c.edge)
  have no : i ∉ A.neighbors i := fun hi => g.sphere.ne ((A.neighbor_iff ..).mp hi) rfl
  have b : (∑ j ∈ insert i (A.neighbors i), mark (c j)) ≤ cap :=
    (sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)).trans co.bound
  rwa [sum_insert no,← w.entire,sum_image w.inj] at b

structure Line where
  m : ℤ
  b : ℤ
  k : ℤ
  min : ℕ
def Line.eval (l : Line) (a d : ℕ) := l.b + l.m * d + l.k * mark a

namespace Plane
variable (P : Plane) (r : Line)

def price (l a : ℕ) (u : ℕ → ℕ) (t : ℕ) :=
  P.unitCost l a (u t) (u (t+1)) (u (t+2)) (u (t+3)) - P.Q l

def Words (a d : ℕ) := ∀ u, Good P.cap a d u →
  ∃ l, P.labels a l ∧ 2*Real.pi*(P.W l:ℝ) ≤ d * (P.Q l:ℝ) ∧
    r.eval a d ≤ ∑ t ∈ range d, P.price l a u t

def High (a d : ℕ) := ∃ l, P.labels a l ∧ 2*Real.pi*(P.W l:ℝ) ≤ d * (P.Q l:ℝ) ∧
  ∃ m : ℤ, r.m ≤ m + P.Q l ∧ r.eval a d ≤ d*m ∧
    ∀ w b c y, w < 5 → b < 5 → c < 5 → y < 5 → mark a + mark b + mark c ≤ P.cap →
      m ≤ P.unitCost l a w b c y - P.Q l

def Bill (a d : ℕ) := P.Words r a d ∨ ∃ h ≤ d, P.High r a h
def Totals := 0 ≤ r.k ∧
  3855308390000 ≤ P.base + (31*r.b + r.m * 174 + r.k * r.min) - 58*P.fee

variable {P r}
theorem sum_price (w : Wheel A i v) (P : Plane) (c : Label → ℕ) (l : ℕ) :
    P.net A c (fun _ => l) i =
      ((∑ t ∈ range (deg A i), P.price l (c i) (fun n => c (v n)) t:ℤ):ℝ) +
      deg A i * (P.Q l:ℝ) - 2*Real.pi*P.W l := by
  rw [net,w.collect]
  simp only [price,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,Int.cast_sub,Int.cast_sum,
    Int.cast_mul,Int.cast_natCast,sub_add_cancel,weight,mul_comm (P.W l:ℝ)]
  apply congrArg (· - 2 * Real.pi * (P.W l:ℝ))
  apply sum_congr rfl
  intro t _
  unfold credit
  rw [w.back,w.next,w.next]

theorem lower (g : Ready31 A) (co : Coloring A c P.cap) (h : P.Bill r (c i) (deg A i)) :
    ∃ l, P.labels (c i) l ∧ (r.eval (c i) (deg A i):ℝ) ≤ P.net A c (fun _ => l) i := by
  obtain ⟨v,w⟩ := wheel_exists g i
  let u := fun n => c (v n)
  have ok := w.good g co
  rcases h with low|⟨d,hd,l,lab,theta,m,slope,base,entries⟩
  · obtain ⟨l,lab,theta,cost⟩ := low u ok
    refine ⟨l,lab,?_⟩
    rw [sum_price w]
    have z : (r.eval (c i) (deg A i):ℝ) ≤ ((∑ t ∈ range (deg A i), P.price l (c i) u t:ℤ):ℝ) := Int.cast_le.mpr cost
    exact le_trans z (by linarith only [theta])
  · refine ⟨l,lab,?_⟩
    have low (t : ℕ) (_ : t ∈ range (deg A i)) : m ≤ P.price l (c i) u t := by
      have z := co.legal g (step g (w.edge (t+1)))
      have q := z.rare
      rw [w.next] at q
      apply entries _ _ _ _ (ok.small _) (ok.small _) (ok.small _) (ok.small _)
      change mark (c i) + mark (c (v (t+1))) + mark (c (v (t+1+1))) ≤ _
      omega
    have z := sum_le_sum low
    rw [sum_const,card_range,nsmul_eq_mul] at z
    have gain := mul_nonneg (sub_nonneg.mpr (Int.ofNat_le.mpr hd)) (sub_nonneg.mpr slope)
    have pay : r.eval (c i) (deg A i) ≤ (∑ t ∈ range (deg A i), P.price l (c i) u t) +
        (deg A i:ℤ)*P.Q l - d*P.Q l := by
      unfold Line.eval at *
      linarith only [gain,base,z]
    rw [sum_price w]
    have a : (r.eval (c i) (deg A i):ℝ) ≤ ((∑ t ∈ range (deg A i), P.price l (c i) u t:ℤ):ℝ) +
        (deg A i:ℝ)*P.Q l - d*P.Q l := by exact_mod_cast pay
    exact a.trans (by linarith only [theta])

theorem exclude {p : Price} {u : Tr} (hy : minimizes Y) (g : Ready31 A) (b : Bounds31 Y)
    (co : Coloring A c P.cap) (num : r.min ≤ count c) (h : P.Continuous p u)
    (sec : P.sectors) (bill : ∀ i, P.Bill r (c i) (deg A i)) (tot : P.Totals r) : False := by
  apply impossible hy g b co h sec (fun i => r.eval (c i) (deg A i)) (fun i => lower g co (bill i))
  have card : (univ : Finset Label).card = 31 := by simp [Label]
  have sum : (∑ i, deg A i) = 174 := g.degrees
  simp only [Line.eval,sum_add_distrib,← mul_sum,← Nat.cast_sum,sum_const,card,nsmul_eq_mul,sum]
  have gain := mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr num) tot.1
  unfold count at gain
  push_cast at gain ⊢
  linarith only [gain,tot.2]
end Plane
end
end T31.Rims
