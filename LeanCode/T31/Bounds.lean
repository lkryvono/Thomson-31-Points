module
public import T31.Side31
public import T31.Longest31
public import T31.Exposure31

@[expose] public section
namespace T31
open Two

theorem bounds_of_ceiling {Y : Config} (hy : minimizes Y) (hu : energy Y ≤ U) : Bounds31 Y :=
  ⟨separation31 hy hu, support31 hy hu, exposure31 hy hu, longest31 hy hu, side16_31 hy hu⟩

theorem p3 (Y : Config) (hy : minimizes Y) (_ : stationary Y) (h : energy Y < 385.530838064) : Bounds31 Y :=
  bounds_of_ceiling hy (by unfold Two.U; linarith)
end T31

-- The local theorem audit includes private lemmas.
