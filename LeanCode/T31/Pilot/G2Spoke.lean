module
public import T31.Signs
@[expose] public section
noncomputable section
namespace G16.Bridge.Check
open T31 T31.Words T31.Slip T31.Face T31.CaseGeometry T31.Assembly T31.Rims T31.Census Finset
open T31.Search.Surface.Invoice Production Receipt31
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 22000

/-- Numeral with its first spoke in the low digit. -/
def pent (f : ℕ → ℕ) : ℕ → ℕ
 | 0 => 0
 | n+1 => f 0 + 5 * pent (fun j => f (j+1)) n
def digit (x j : ℕ) := Nat.mod (Nat.div x (Nat.pow 5 j)) 5

theorem digits {f : ℕ → ℕ} (h : ∀ i, f i < 5) (n : ℕ) :
    pent f n < 5^n ∧ ∀ j < n, digit (pent f n) j = f j := by
  induction n generalizing f with
  | zero => simp [pent]
  | succ n ih =>
    obtain ⟨le,rep⟩ := ih (f:=fun i => f (i+1)) (fun _ => h _)
    have h0 := h 0
    rw [pent]
    constructor
    · rw [pow_succ]; omega
    intro j lt
    cases j with
    | zero =>
      change (_ + 5 * pent (fun j => f (j+1)) n) / (5^0) % 5 = _
      rw [pow_zero,Nat.div_one]; omega
    | succ j =>
      change (f 0 + 5 * pent (fun j => f (j+1)) n) / 5^(j+1) % 5 = _
      rw [pow_succ',← Nat.div_div_eq_div_mul,
        show (f 0+5*pent (fun j => f (j+1)) n)/5=pent (fun j => f (j+1)) n by omega]
      exact rep j (by omega)

def atR (d x j : ℕ) := bif Nat.beq j (d+4) then d else digit x j
structure Possible (d x : ℕ) : Prop where
  mid : d<5
  bound : x<5^(d+4)
  spokes : ∀ j<d+4, 0<d+digit x j
  rim : ∀ j<d+4, 0<digit x j + digit x ((j+1)%(d+4))
  pair : ∀ i j, i<j → j≤d+4 → atR d x i=4 → atR d x j≠4

variable {Y : Config} {A : Faceted Y} {i : T31.Label} {v : ℕ → T31.Label}
theorem possible (a : Actual A) (w : Wheel A i v) :
    Possible (color A i) (pent (fun j => color A (v j)) (deg A i)) := by
  have g := a.ready
  have d : color A i+4=deg A i := Nat.sub_add_cancel (g.four i)
  have p := Ledger15.palette_color g a.max a.eight
  obtain ⟨bound,e⟩ := digits (f:=fun j => color A (v j)) (fun _ => p.range _) (deg A i)
  refine ⟨p.range _,d.symm ▸ bound,?_,?_,?_⟩
  · rw [d]
    intro j h
    rw [e j h]
    exact p.adj _ _ (w.edge _)
  · rw [d]
    intro j h
    rw [e j h,e _ (Nat.mod_lt _ (by omega)),w.wrap,← w.next]
    exact p.adj _ _ (g.sphere.rev (step g (w.edge j)).c.edge)
  · intro j k lo hi m b
    have q {x : T31.Label} (h : color A x=4) : x∈eight A :=
      mem_filter.mpr ⟨mem_univ _,by unfold color at h;omega⟩
    have dj : Nat.beq j (color A i + 4)=false :=
      Bool.eq_false_iff.mpr (fun z => by have := Nat.beq_eq.mp z; omega)
    rw [atR,dj,cond_false,e j (by omega)] at m
    by_cases h : k=color A i+4
    · rw [atR,Nat.beq_eq.mpr h,cond_true] at b
      exact g.sphere.ne (w.edge j) (Finset.card_le_one.mp a.eight _ (q b) _ (q m))
    · have dk := Bool.eq_false_iff.mpr (fun z => h (Nat.beq_eq.mp z))
      rw [atR,dk,cond_false,e k (by omega)] at b
      exact (ne_of_lt lo) (w.inj (mem_range.mpr (by omega)) (mem_range.mpr (by omega))
        (Finset.card_le_one.mp a.eight _ (q m) _ (q b)))

/-- The mask at each multiplicity contains the slots of exactly this local count.
For soundness the checker needs only inclusion. -/
structure Atlas where
  size : ℕ
  row : ℕ → ℕ
  hist : ℕ → ℕ → ℕ

def cnt (q x : ℕ) : ℕ → ℕ
 | 0 => 0
 | n+1 => cnt q x n + Redis.one q (letter x n)
def tallyAt (x q : ℕ) := Redis.one q (center x) + cnt q x (center x+4)

theorem cntSum (q x n : ℕ) :
    cnt q x n = ∑ j ∈ range n, Redis.one q (letter x j) := by
  induction n <;> simp [cnt, *,sum_range_succ]

theorem fits (a : Actual A) {x : ℕ} (s : Seen A i x v) (q : ℕ) (hq : q<5) :
    tallyAt x q ≤ Ledger15.multiplicity (index A) q := by
  rw [Ledger15.counts_eq a.ready a.max a.eight q hq]
  unfold tallyAt
  rw [s.num,s.mid,cntSum]
  change _ ≤ ∑ j, Redis.one q (color A j)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
      (subset_univ (insert i (A.neighbors i))) (fun _ _ _ => Nat.zero_le _))
  have no : i ∉ A.neighbors i := fun h => a.ready.sphere.ne ((A.neighbor_iff ..).mp h) rfl
  rw [sum_insert no,← s.wheel.entire,sum_image s.wheel.inj]
  refine add_le_add (le_refl _) (sum_le_sum (fun j m => ?_))
  rw [s.letters j (by have := mem_range.mp m; omega)]

end G16.Bridge.Check
end
