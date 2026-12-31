module
public import T31.BindPricesB
public import T31.BindPricesC

@[expose] public section
namespace T31.Labels.Bind
open Axes Rims Outer Face Lanes

variable {p : Program} {s : Source} {l u : Partition}

theorem edge_ready (ok : s.ready p edge1.B edge1.base l u = true)
    (w : p.W = X2BW) (prices : p.T = X2BT) :
    TableOK edge1 (s.outer.c s.L).price (four s.P) := by
  have t := s.table_ok p edge1.B edge1.base ok
  unfold Source.table at t
  rw [w,prices] at t
  exact prices_B t

theorem near_ready (ok : s.ready p nearA.B nearA.base l u = true)
    (w : p.W = X2CW) (prices : p.T = X2CT) :
    TableOK nearA (s.outer.c s.L).price (four s.P) := by
  have t := s.table_ok p nearA.B nearA.base ok
  unfold Source.table at t
  rw [w,prices] at t
  exact prices_C t
end T31.Labels.Bind

-- The local theorem audit includes private lemmas.
