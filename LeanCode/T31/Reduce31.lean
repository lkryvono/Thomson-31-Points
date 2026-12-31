module
public import T31.Bounds
public import T31.NoThree31
public import T31.Test2

@[expose] public section

/-! All geometry fields discharged. The final ledger must still identify the
reference orbit on every surviving hull. -/
namespace T31
open Thomson31 CaseGeometry

theorem from_classify
    (classify : ∀ d, IsReference d → ∀ Y, minimizes Y → stationary Y →
      ∀ A : Faceted Y, Ready31 A → T31.Congruent Y (X d)) : Statement :=
  thomson_31_from_search {
    p3 := p3
    three := fun _ h _ b A => noThree31 h b A
    test2 := fun _ h _ _ A g => test2_31 h A g
    classify := classify
  }
end T31

-- The local theorem audit includes private lemmas.
