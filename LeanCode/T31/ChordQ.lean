module
public import T31.CellLower

@[expose] public section

/- Pure chord derivatives in the coordinates used by the folded tables. -/
namespace T31.Face.Chord
noncomputable section
open Real Jet

def b (r : ℝ) := r*(1-r^2/4)
def bp (r : ℝ) := 1-3*r^2/4
def h (r x y : ℝ) := r*(dot.v r-x*y)/Δ (dot.v r) x y
def p (r x y : ℝ) := -(y-dot.v r*x)/b r
def qi (r x y : ℝ) := 1-r*h r x y
def qj (r x y : ℝ) :=
  -r*x/b r - p r x y*(bp r/b r) - p r x y*h r x y
def qs (r x y : ℝ) := qi r x y + qj r x y + qj r y x
def Den (r x y : ℝ) := √(Δ (dot.v r) x y)

theorem b_id (r : ℝ) : 1 - (dot.v r)^2 = r*b r := by
  simp only [dot,b]; ring

theorem h_swap (r x y : ℝ) : h r y x = h r x y := by
  rw [h,h,Δ_swap,mul_comm y]

variable {r x y : ℝ}
theorem own_dd (g : 0 < Δ (dot.v r) x y) :
    ((own x y).comp dot).dd r = qi r x y / Den r x y := by
  have hd := Real.sqrt_pos.mpr g
  simp only [comp,own,qi,h,Den]
  change (x*y-dot.v r)/(Δ (dot.v r) x y * √(Δ (dot.v r) x y))*(-r)^2 +
    -(1 / √(Δ (dot.v r) x y))*(-1) = _
  field_simp
  ring

private theorem off_aux (r z x y B G D : ℝ) (hr : r ≠ 0) (hb : B ≠ 0)
    (hg : G ≠ 0) (hd : D ≠ 0) :
    ((z*x-y)*(y*x-z)*(r*B) - (2*z*(z*x-y)+x*(r*B))*G) /
       ((r*B)^2*(G*D))*(-r)^2 + (y-z*x)/((r*B)*D)*(-1) =
    (-r*x/B - (-(y-z*x)/B)*((2*z-B/r)/B) - (-(y-z*x)/B)*(r*(z-x*y)/G)) / D := by
  field_simp
  ring

theorem off_dd (hr : r ≠ 0) (hz : (dot.v r)^2 < 1)
    (g : 0 < Δ (dot.v r) x y) :
    ((off x y).comp dot).dd r = qj r x y / Den r x y := by
  have hb : b r ≠ 0 := by
    have := sub_pos.mpr hz
    rw [b_id] at this
    exact right_ne_zero_of_mul this.ne'
  have e : bp r = 2*dot.v r-b r/r := by
    simp only [bp,b,dot]; field_simp; ring
  have rot : Δ x (dot.v r) y = Δ (dot.v r) x y := by rw [Δ_swap, Δ_rot]
  simp only [comp,off,rot,b_id,qj,p,h,Den,e]
  exact off_aux r (dot.v r) x y _ _ _ hr hb g.ne' (Real.sqrt_pos.mpr g).ne'

theorem angular_dd (i j k : Branch) (hr : r ≠ 0) (hz : (dot.v r)^2 < 1)
    (g : 0 < Δ (dot.v r) x y) :
    (Branch.angular i j k x y).dd r =
    (i.w*qi r x y + j.w*qj r x y + k.w*qj r y x) / Den r x y := by
  have g' : 0 < Δ (dot.v r) y x := by rw [Δ_swap]; exact g
  have eq : Den r y x = Den r x y := by rw [Den,Den,Δ_swap]
  simp only [Branch.angular,add,scale,own_dd g,off_dd hr hz g,off_dd hr hz g',eq]
  ring

end
end T31.Face.Chord
