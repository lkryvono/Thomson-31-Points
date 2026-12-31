module
public import T31.TriCert
public import T31.TriJoin
public import T31.TriData31

@[expose] public section
namespace T31
open CaseGeometry

theorem noThree31 {Y : Config} (hy : minimizes Y) (b : Bounds31 Y) (A : Faceted Y) : A.NoThree :=
  Fan.noThree_of (Two.triCert_of Two.tri31_ok) hy.1
    (by unfold Two.U; linarith [Orbit.minimum_ceiling hy]) b A
end T31

-- The local theorem audit includes private lemmas.
