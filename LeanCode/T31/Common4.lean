module
public import T31.RadReal
public import T31.R6.Common

@[expose] public section
namespace T31.One
open CaseGeometry
theorem pairTest_of_min {Y : Config} {A : Faceted Y} (hy : minimizes Y) (b : Bounds31 Y) (g : Ready31 A) : PairTest A :=
  fun i j ij _ none => le_of_not_gt fun h => none (Neighbor.common1049 hy b g ij h.le)
end T31.One
