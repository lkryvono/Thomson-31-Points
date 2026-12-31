module
public import T31.QuadConclude
public import T31.QuadAxes
public import T31.QuadDone0
public import T31.QuadDone1
public import T31.QuadDone2
public import T31.QuadDone3

@[expose] public section
namespace T31
namespace Quad
theorem proof31 : Proof where
  core := covered0
  border := covered1
  plain := covered2
  back := covered3
  radial := by
    intro a ha
    simp only [bands,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact axis0
    · exact axis1
    · exact axis2
    · exact axis3
    · exact axis4
    · exact axis5
    · exact axis6
    · exact axis7
    · exact axis8
end Quad
open CaseGeometry

theorem test2_31 {Y : Config} (hy : minimizes Y) (A : Faceted Y)
    (g : Face.Geometry A) : A.Test2 := Quad.test2_of Quad.proof31 hy g
end T31

-- The local theorem audit includes private lemmas.
