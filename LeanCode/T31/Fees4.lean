module
public import T31.Field4
public import T31.LaneBill

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane
open Cert Finset
noncomputable section

open Form CaseGeometry
open scoped RealInnerProductSpace
def mainP (d : Data) (n : ℕ) (r : ℝ) :=
  let e := ends d n
  r⁻¹ / 2 - ∑ l : Fin 24,
      ((chargeM d l e.1 e.2:ℝ)/scale) * Zonal.P (l.val+1) (T31.Face.Jet.dot.v r)
def vecAt (d : Data) (n : ℕ) (r : ℝ) : V :=
  !₂[pieceFun d (target48 d n 0) r,pieceFun d (target48 d n 1) r,pieceFun d (target48 d n 2) r]

def fees (d : Data) (dr : ℕ) (r : ℝ) : Fees ℝ :=
  let n := dr/2
  let V := vecAt d n r
  let B := pieceFun d (offset56 d n) r
  let W := pieceFun d (weight40 d d.w n) r/2
  let m := pieceFun d (weight40 d d.m n) r
  let A := pieceFun d (weight40 d d.A (opp d n)) r
  let f := mainP d n r + signD dr*B
  if linked d n then
    ⟨f+billC A m V, W, if dr%2=0 then billU r m V else billV r m V,
      if dr%2=0 then billV r m V else billU r m V,signD dr*billZ r m V⟩
  else ⟨f,W,0,0,0⟩

def rowCost (d : Data) (dr i : ℕ) (r u v : ℝ) :=
   (point (fees d dr r) r u v).cost i

def billP (d : Data) (i : ℕ) (x y z : ℝ) :=
  Form.bill (fees d (dir d i 0) x) (fees d (dir d i 1) y) (fees d (dir d i 2) z)
    (weight d i 0) (weight d i 1) (weight d i 2) x y z

theorem bill_split (d : Data) (i : ℕ) (x y z : ℝ) :
    billP d i x y z =
     rowCost d (dir d i 0) (weight d i 0) x y z +
     rowCost d (dir d i 1) (weight d i 1) y z x +
     rowCost d (dir d i 2) (weight d i 2) z x y := rfl

variable {Y : Config} {d : Data}
theorem mainP_real (g : admissible Y) (d : Data) (n : ℕ) :
    mainP d n (length Y d n) = residual d Y (ends d n).1 (ends d n).2 / 2 := by
  unfold mainP length residual
  dsimp only
  rw [Labels.dot_chord g,← mul_sum]
  ring

theorem vecAt_real (s : Span Y d) {n : ℕ} (a : n<87) (h : knots d = true) :
    vecAt d n (length Y d n) = s.vector n := by
  simp only [vecAt,span_equal s a h,Span.vector]

theorem dot_real (g : admissible Y) (i j : Label) :
    T31.Face.Jet.dot.v (chord Y i j) = product Y i j := Labels.dot_chord g i j

theorem swap_ang (r x y : ℝ) : angle r x y = angle r y x := by
  unfold angle
  rw [mul_comm x y,mul_comm (1-x^2) (1-y^2)]

theorem swap_prod (Y : Config) (i j : Label) : product Y i j = product Y j i :=
  real_inner_comm _ _

theorem rev_det (r x y : ℝ) : detR r x y = detR r y x := by
  unfold detR gram
  rw [T31.Face.Δ_swap]

end
end T31.One.Lane
