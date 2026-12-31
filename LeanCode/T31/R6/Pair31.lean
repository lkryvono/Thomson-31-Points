module
public import T31.R6.Reduce

/-!
Short distances in a minimizer. The distances of two disjoint pairs of points have a sum above 1.055
(`disjoint_of_min`), and two points at a distance of at most 1.049 have a common neighbour in the hull
(`common_of_min`).
-/

@[expose] public section
namespace T31
open CaseGeometry

theorem disjoint_of_min {Y : Config} (hy : minimizes Y) {i j k l : Label}
    (ij : i ≠ j) (kl : k ≠ l) (ki : k ≠ i) (kj : k ≠ j) (li : l ≠ i) (lj : l ≠ j) :
    1.055 < chord Y i j + chord Y k l :=
  Two.disjoint31 hy (p3 _ hy (stationary_of_minimizes hy)
    (Orbit.minimum_ceiling hy)).sep ij kl ki kj li lj

theorem common_of_min {Y : Config} {A : Faceted Y} (hy : minimizes Y) (g : Ready31 A)
    {i j : Label} (ij : i ≠ j) (d : chord Y i j ≤ 1.049) : ∃ k, A.Edge i k ∧ A.Edge j k :=
  Neighbor.common1049 hy (p3 _ hy (stationary_of_minimizes hy)
    (Orbit.minimum_ceiling hy)) g ij d
end T31
