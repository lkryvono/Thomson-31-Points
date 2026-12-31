module
public import T31.Plan13

@[expose] public section
set_option maxRecDepth 8192
namespace T31.Words.Plan
open CaseGeometry Face Finset Rims Assembly Search.P
noncomputable section

variable {Y : Config} (A : Faceted Y) (P : Plan)
structure Valid : Prop where
  price : P.p.Valid
  shares : ∀ i j k, A.atlas.Tri j i k → P.a i j + P.a j k + P.a k i = 3000000
  rev : ∀ i j, A.Edge i j → P.e i j = -P.e j i
  spoke : ∀ i j, A.Edge i j → P.sp i j = -P.sp j i

def bill (i : Label) := ∑ j ∈ A.neighbors i, P.part A i j

variable {P A}
theorem sum_slope (g : Ready31 A) (P : Plan) : total A (P.slope A) = 0 := by
  apply sum_eq_zero
  intro i _
  unfold slope
  rw [← mul_sum]
  have z := sum_zero g i
  unfold dev at z
  rw [← mul_sum] at z
  rw [(mul_eq_zero.mp z).resolve_left (by norm_num),mul_zero]

theorem share_bill (g : Ready31 A) (h : P.Valid A) :
    (∑ i, P.bill A i) = Fix.sc*(∑ s ∈ A.tiles, P.p.tileValue A s) := by
  have wire0 : total A P.wire = 0 := by
    apply cancel g
    intro i j e
    unfold wire
    rw [h.rev i j e]
    ring
  have z : total A (P.net A) = total A (P.part A) := by
    calc
      _ = total A (P.part A) + total A P.wire - total A (P.slope A) - total A P.sp := by
        simp only [total,net,sum_sub_distrib,sum_add_distrib]
      _ = _ := by rw [wire0,sum_slope g,cancel g P.sp h.spoke];ring
  change total A (P.part A) = _
  rw [← z,← charge_sum g,mul_sum]
  apply sum_congr rfl
  intro s hs
  obtain ⟨i,j,k,t,rfl⟩ := Plane.order_face g hs
  rw [at_charge g _ t hs]
  exact P.tri g t hs (h.shares i j k t)

theorem hull (g : Ready31 A) (h : P.Valid A) :
    Fix.sc * P.p.base + (∑ i, P.bill A i) ≤ Fix.sc * energy Y := by
  rw [share_bill g h,← mul_add]
  exact mul_le_mul_of_nonneg_left (P.p.hull_bound A g.geo h.price) Fix.pos.le

def upper : ℝ := 3855308390000
theorem ceiling (hy : minimizes Y) : Fix.sc * energy Y ≤ upper := by
  unfold upper Fix.sc
  linarith only [Orbit.minimum_ceiling hy]

structure Series (A : Faceted Y) (allows : PartialKey) (price : Entry) (lane : ℕ)
    extends LaneBudget allows price lane where
  data : Plan
  low : Label → ℝ
  valid : data.Valid A
  full : payable p low (data.bill A)
  rounding : upper ≤ Fix.sc*data.p.base + (∑ i, low i) + 10*(B:ℝ)

theorem price_ok {allows : PartialKey} {price : Entry} (g : Ready31 A) (hy : minimizes Y)
    (cert : ∀ lane, lane<4 → Nonempty (Series A allows price lane)) :
    PriceOK allows price := by
  apply prices
  intro lane hl
  obtain ⟨s⟩ := cert lane hl
  exact ⟨s.toLaneBudget,budget s.full ((hull g s.valid).trans (ceiling hy)) s.rounding⟩
end
end T31.Words.Plan
