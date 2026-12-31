module

@[expose] public section
/- One numbered completion of one fixed degree class. The producer instantiates
   allows and admit with the semantic compatibility predicates. The consumer
   must establish those predicates on each bill, and jointly match key and fee.
   No dependence on a search representation or on a kernel packing width. -/
namespace T31.Search.P

abbrev Codes := Nat × Nat × Nat
abbrev PartialKey := Nat → Nat → Nat → Prop -- lane, centre, 29-bit key
abbrev Entry := Nat → Nat → Prop -- key and fee in the same tagged row

def PriceOK (allows : PartialKey) (price : Entry) : Prop :=
  ∀ lane, lane < 4 → ∀ cs : List Nat, cs.Nodup → (∀ c ∈ cs, c < 31) →
    ∀ q f : Nat → Nat, (∀ c ∈ cs, allows lane c (q c) ∧ price (q c) (f c)) →
      (cs.map f).sum ≤ 10000000

-- The two projections of a single list retain duplicates and their order.
-- admit binds the correction (including remaining quotas), faces and exchanges.
def TableOK (admit : Nat → List Nat → Prop) (wild : Entry) (base stride : Nat) : Prop :=
  ∀ (total : Nat) (bill : List (Nat × Nat)), admit total (bill.map Prod.fst) →
    bill.length ≤ 58 → (∀ p ∈ bill, wild p.1 p.2) →
      total + (bill.map Prod.snd).sum ≤ base + stride * bill.length

end T31.Search.P

namespace T31.Search.P
-- Signed raw entry at scale 10^10, before mixtures or Wild compression.
-- valid includes a fixed choice of coefficients and its geometric domain.
def RawOK (valid : Nat → Nat → Nat → Int → Prop)
    (price : Nat → Nat → Nat → Int) : Prop :=
  ∀ i j k : Nat, i < 72 → j < 72 → k < 72 → valid i j k (price i j k)
end T31.Search.P
