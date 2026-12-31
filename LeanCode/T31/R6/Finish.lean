module
public import T31.R6.P11
public import T31.R6.P12
public import T31.R6.Pair31

/-!
# The degrees of the vertices

`degrees_of_min`: in the convex hull of a minimizer every vertex has at most eight neighbours, and at most
one vertex has eight. `finish` derives the theorem from the results of the search.
-/

@[expose] public section

namespace T31
open CaseGeometry
theorem degrees_of_min {Y : Config} {A : Faceted Y} (hy : minimizes Y) (g : Ready31 A) :
    (∀ i, (A.neighbors i).card ≤ 8) ∧ (Assembly.eight A).card ≤ 1 := by
  have b := p3 _ hy (stationary_of_minimizes hy) (Orbit.minimum_ceiling hy)
  have hi := degree31 A hy b g
  exact ⟨hi,eights31 A hy b g hi⟩
end T31

namespace T31.Assembly
theorem remaining (s : Plan) (prices : Prices s) (tables : Tables s) (search : SearchOK s)
    (route : Route s) (labels : LabelsOK s) (cover : Cover s) : Classification :=
  classify s T31.p3 T31.degree31 T31.eights31 T31.common_for_classify
    prices tables search route labels cover

theorem finish (s : Plan) (prices : Prices s) (tables : Tables s) (search : SearchOK s)
    (route : Route s) (labels : LabelsOK s) (cover : Cover s) : Thomson31.Statement :=
  T31.from_classify (remaining s prices tables search route labels cover)
end T31.Assembly
