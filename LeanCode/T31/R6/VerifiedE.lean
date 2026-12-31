module
public import T31.R6.Checks
public import T31.R6.GateE4
public import T31.R6.GateE5
public import T31.R6.GateE6
public import T31.R6.GateE7
public import T31.R6.GateE8

@[expose] public section
namespace T31.Wide.E
open Rims
set_option maxHeartbeats 14000000
set_option maxRecDepth 8192
theorem totals : B.plane.Totals L := by unfold Plane.Totals; decide +kernel
theorem sector : B.plane.sectors := Book.sec (by decide +kernel)
theorem credit4 : B.plane.Words L 0 4 := by
  refine Book.words (b:=123163736795019) (by decide) (by decide) (by decide) (by decide +kernel) ?_ gate4
  intro l hl
  rw [show B.labels 0 = [0, 1, 2, 3, 4, 5] by rfl] at hl
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hl
  rcases hl with rfl|rfl|rfl|rfl|rfl|rfl <;> apply Book.theta <;> unfold Book.angles <;> decide +kernel
theorem credit5 : B.plane.Words L 1 5 := by
  refine Book.words (b:=118753460026473) (by decide) (by decide) (by decide) (by decide +kernel) ?_ gate5
  intro l hl
  rw [show B.labels 1 = [6, 7, 8, 9, 10, 11] by rfl] at hl
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hl
  rcases hl with rfl|rfl|rfl|rfl|rfl|rfl <;> apply Book.theta <;> unfold Book.angles <;> decide +kernel
theorem credit6 : B.plane.Words L 2 6 := by
  refine Book.words (b:=114343183257927) (by decide) (by decide) (by decide) (by decide +kernel) ?_ gate6
  intro l hl
  rw [show B.labels 2 = [12, 13, 14, 15, 16, 17] by rfl] at hl
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hl
  rcases hl with rfl|rfl|rfl|rfl|rfl|rfl <;> apply Book.theta <;> unfold Book.angles <;> decide +kernel
theorem credit7 : B.plane.Words L 3 7 := by
  refine Book.words (b:=109932906489381) (by decide) (by decide) (by decide) (by decide +kernel) ?_ gate7
  intro l hl
  rw [show B.labels 3 = [18, 19, 20, 21, 22, 23] by rfl] at hl
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hl
  rcases hl with rfl|rfl|rfl|rfl|rfl|rfl <;> apply Book.theta <;> unfold Book.angles <;> decide +kernel
theorem credit8 : B.plane.Words L 4 8 := by
  refine Book.words (b:=105521918527384) (by decide) (by decide) (by decide) (by decide +kernel) ?_ gate8
  intro l hl
  rw [show B.labels 4 = [24] by rfl] at hl
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hl
  rcases hl with rfl <;> apply Book.theta <;> unfold Book.angles <;> decide +kernel
theorem certified : Many B.plane L := ⟨totals,sector,credit4,credit5,credit6,credit7,credit8⟩
end T31.Wide.E
