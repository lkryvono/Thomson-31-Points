module
public import T31.Redis14

@[expose] public section
set_option maxRecDepth 8192
namespace T31.Redis
open CaseGeometry Face Finset Rims Search.P
noncomputable section

namespace Data
variable {Y : Config} (A : Faceted Y) (d : Data) (c : Label → ℕ)
def moved (raw : Label → ℕ) (i : Label) := (raw i:ℤ)+d.adjust A c i
def limit (B : ℤ) := B - ∑ i, d.low (c i)
variable {A d c} {cap : ℕ} {raw : Label → ℕ} {B : ℤ}
theorem at_most (g : Ready31 A) (h : d.Palette A c cap) (z : d.check = true)
    (b : ∑ i, (raw i:ℤ) ≤ B) :
    ∑ i, (d.moved A c raw i - d.low (c i)) ≤ d.limit c B := by
  simp only [moved,sum_sub_distrib,sum_add_distrib,limit]
  have := d.total_le g h z;omega

theorem excluded (g : Ready31 A) (h : d.Palette A c cap) (z : d.check = true)
    (b : ∑ i, (raw i:ℤ) ≤ B) (lo : ∀ i, d.low (c i) ≤ d.moved A c raw i)
    (neg : d.limit c B < 0) : False := by
  have a := at_most g h z b
  exact neg.not_ge ((sum_nonneg (fun i _ => sub_nonneg.mpr (lo i))).trans a)

structure Lane (A : Faceted Y) (allows : PartialKey) (price : Entry) (lane : ℕ)
    extends Words.LaneBudget allows price lane where
  d : Data
  cap : ℕ
  col : Label → ℕ
  raw : Label → ℕ
  prev : ℤ
  palette : d.Palette A col cap
  check : d.check = true
  src : ∑ i, (raw i:ℤ) ≤ prev
  words : ∀ i, (p i:ℤ) ≤ d.moved A col raw i - d.low (col i)
  cost : d.limit col prev ≤ B

theorem price_ok {allows : PartialKey} {price : Entry} (g : Ready31 A)
    (cert : ∀ lane, lane<4 → Nonempty (Lane A allows price lane)) :
    PriceOK allows price := by
  apply Words.prices
  intro lane hl
  obtain ⟨a⟩ := cert lane hl
  have t := ((sum_le_sum (s:=univ) (fun i _ => a.words i)).trans
    (at_most g a.palette a.check a.src)).trans a.cost
  exact ⟨a.toLaneBudget,by exact_mod_cast t⟩

theorem wheel {i : Label} {v : ℕ → Label} (d : Data) (w : Wheel A i v) (c : Label → ℕ) :
    d.adjust A c i = ∑ n ∈ range (Assembly.deg A i),
      d.Z (c i) (c (v n)) (c (v (n+1))) (c (v (n+2))) (c (v (n+3))) := by
  have t := w.collect (d.amt A c i)
  have e : d.adjust A c i = ∑ n ∈ range (Assembly.deg A i), d.inc A c i (v (n+1)) := by
    unfold amt at t
    unfold adjust
    exact_mod_cast t
  rw [e]
  apply sum_congr rfl
  intro n _
  unfold inc
  rw [w.back,w.next,w.next]
end Data
end
end T31.Redis
