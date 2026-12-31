module
public import T31.RawBill

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane.Fix
open Cert T31.Face
noncomputable section

open Set Form Block
set_option maxRecDepth 8192
structure KJ (x y : Jet) (s v m : ℝ) : Prop where
  a : x.v s = v
  b : y.v s = v
  d : y.d s - x.d s = m
def JD (x y : Jet) (s m : ℝ) := y.d s - x.d s = m
variable {x x' y y' : Jet} {s v m w g a b : ℝ}
theorem KJ.prod (u : KJ x x' s v m) (t : KJ y y' s w g) :
    KJ (x.mul y) (x'.mul y') s (v*w) (m*w+v*g) := by
  obtain ⟨a,b,c⟩ := u
  obtain ⟨e,f,h⟩ := t
  constructor <;> simp only [Jet.mul,a,b,e,f,← c,← h] <;> ring
theorem KJ.sum (u : KJ x x' s v m) (t : KJ y y' s w g) :
    KJ (x.add y) (x'.add y') s (v+w) (m+g) := by
  obtain ⟨a,b,c⟩ := u
  obtain ⟨e,f,h⟩ := t
  constructor <;> simp only [Jet.add,a,b,e,f,← c,← h] <;> ring
theorem KJ.mul (u : KJ x x' s v m) (c : ℝ) :
    KJ (Jet.scale c x) (Jet.scale c x') s (c*v) (c*m) := by
  constructor <;> simp only [Jet.scale,u.a,u.b,← u.d] <;> ring
theorem KJ.same (p : Jet) (s : ℝ) : KJ p p s (p.v s) 0 :=
  ⟨rfl,rfl,sub_self _⟩
def sgnQ (b : Bool) : ℚ := bif b then -1 else 1
theorem KJ.flip (u : KJ x x' s v m) (h : Bool) :
    KJ (flipJ h x) (flipJ h x') s (↑(sgnQ h)*v) (↑(sgnQ h)*m) := by
  cases h
  · simpa [sgnQ,flipJ] using u
  simpa [sgnQ,flipJ] using u.mul (-1)
theorem KJ.twice (u : KJ x x' s v m) : KJ (twiceJ x) (twiceJ x') s (2*v) (2*m) := by
  rw [two_mul,two_mul];exact u.sum u

def kRat (v : ℕ) : ℚ := (v:ℚ)/100000000000
def qv (v : ℕ) : ℚ := ((v:ℚ)-big)/100000000000
def q56 (t n : ℕ) : ℚ := ((at56 t n:ℚ)-U)/100000000000
def slopeQ (d : Data) (k : ℕ) (f : ℕ → ℕ) :=
   ((f (k+1):ℚ)-f k)/((at40 d.kn (k+1):ℚ)-at40 d.kn k)
def deltaQ (d : Data) (k : ℕ) (f : ℕ → ℕ) := slopeQ d (k+1) f - slopeQ d k f

theorem cast_qv (v : ℕ) : ((qv v:ℚ):ℝ) = val v := by
  unfold qv val scale;push_cast <;> norm_num
theorem cast_q56 (t n : ℕ) : ((q56 t n:ℚ):ℝ) = fld t n := by
  unfold q56 fld rdS scale;push_cast <;> norm_num
theorem cast_slope (d : Data) (k : ℕ) (f : ℕ → ℕ) (s : ℝ) :
    ((slopeQ d k f:ℚ):ℝ) = (arc d k f).d s := by
  unfold slopeQ;push_cast <;> rfl
theorem KJ.arcQ {d : Data} {k : ℕ} (hk : knots d = true) (b : k+1<d.k-1)
    (f : ℕ → ℕ) :
    KJ (arc d k f) (arc d (k+1) f) (knot d (k+1)) (qv (f (k+1))) (deltaQ d k f) := by
  have P := (spanK hk (show k<d.k-1 by omega)).width
  have Q := (spanK hk (show k<d.k-1 by omega)).trim
  rw [cast_qv,deltaQ,Rat.cast_sub,cast_slope d (k+1) f (knot d (k+1)),cast_slope d k f (knot d (k+1))]
  constructor
  · have j := ext_mix (f k) (f (k+1)) (show at40 d.kn k<at40 d.kn (k+1) by omega) 1
    simp only [mixR,sub_self,zero_mul,zero_add,one_mul] at j
    exact j
  · change val (f (k+1)) + rise (at40 d.kn (k+1)) (at40 d.kn (k+1+1)) (f (k+1)) (f (k+1+1)) * (knot d (k+1) - knot d (k+1)) = _
    rw [sub_self,mul_zero,add_zero]
  rfl

end
end T31.One.Lane.Fix
