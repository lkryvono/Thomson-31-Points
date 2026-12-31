module
public import T31.QuadBox
@[expose] public section
namespace T31.Quad
def radius (a b c d e f : Box) := d*(a-a.mid) + e*(b-b.mid) + f*(c-c.mid)
def xcap (h a b c : Box) :=
  let p := a*a+b*b-c*c
  4*(a*a)*(b*b)-p*p-h*(a*a)*(b*b)*(c*c)
def xdc (h a b c : Box) := 2*a*(2*(b*b+c*c-a*a)-h*(b*b)*(c*c))
def plane (h a b c : Box) := xcap h a.mid b.mid c.mid +
  radius a b c (xdc h a b c) (xdc h b c a) (xdc h c a b)
def cs : Int := 1124000727777607680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def cosNum (t : Int) := (1124000727777607680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 - t*t*(562000363888803840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 - t*t*(46833363657400320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 - t*t*(1561112121913344000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 - t*t*(27877002177024000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 - t*t*(309744468633600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 - t*t*(2346549004800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 - t*t*(12893126400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 - t*t*(53721360000000000000000000000000000000000000000000000000000000000000000000000000 - t*t*(175560000000000000000000000000000000000000000000000000 - t*t*(462000000000000000000000000 - t*t*1)))))))))))
def dn : Int := 2*scale*scale
def dd (r : Int) := dn - r*r
def compareCos (t r u v : Int) : Bool :=
  let g := cosNum t
  let z := dd r
  let x := dd u
  let y := dd v
  let K := dn*z-x*y
  let L := (dn*dn-x*x)*(dn*dn-y*y)
  let A := K*K*(cs*cs)
  let B := g*g*L
  decide (0 ≤ t ∧ t ≤ 3141592653589 ∧
    ((0 ≤ g ∧ (K ≤ 0 ∨ A ≤ B)) ∨ (K ≤ 0 ∧ B ≤ A)))
structure Rail where
  a : Int
  b : Int
  k : Int
  d : Int
  w : Int

def quarter := pt 250000000000
def half := pt 500000000000
def xdot (a : Box) := 1 - a*a*half
def Rail.T (i : Rail) (a : Box) := pt i.k + pt i.d * a
def Rail.atMid (i : Rail) (q : Int) (a b c : Box) (t : Int) :=
  pt i.a + pt i.b*a + i.T a * (a*a-b*b-c*c) * recPos (2*b*c) + pt (q+i.w) * pt t
def xoff (j : Rail) (a b c : Box) :=
  j.T b * (a*a+b*b-c*c) * recPos (2*(a*a)*c)
def xown (i : Rail) (a b c : Box) :=
  pt i.b + (pt i.d*(a*a-b*b-c*c) + 2*i.T a*a) * recPos (2*b*c)
def xaw (i j k : Rail) (q : Int) (a b c : Box) :=
  a * (pt i.w + (pt q * (b*b+c*c-a*a) -
    (pt j.w * (xdot c - xdot a * xdot b) + pt k.w * (xdot b - xdot a * xdot c)) * 4 *
    recPos (a*a)) * recPos (4-a*a))
def xgrad (i j k : Rail) (q m : Int) (h s a b c : Box) :=
  xown i a b c - xoff j a b c - xoff k a c b +
  xaw i j k q a b c * recPos s - pt m * xdc h a b c

def domain (a : Box) := decide (519000000000 ≤ a.lo ∧ a.hi ≤ 1062300000000)
def divOK (a b c : Box) :=
  decide (0 < (2*b*c).lo ∧ 0 < (2*b.mid*c.mid).lo ∧
    0 < (2*(a*a)*c).lo ∧ 0 < (2*(a*a)*b).lo ∧ 0 < (a*a).lo ∧ 0 < (4-a*a).lo)
def rootOK (s z : Box) :=
  decide (0 < s.lo ∧ s.lo ≤ s.hi ∧ s.lo*s.lo ≤ scale*z.lo ∧ scale*z.hi ≤ s.hi*s.hi)
structure Key where
  m : Int
  s : Box
  t : Int
  u : Int
  v : Int
def test (i j k : Rail) (q : Int) (h a b c : Box) (w : Key) (L : Int) :=
  let r := a.mid
  let u := b.mid
  let v := c.mid
  let m := w.m
  let s := w.s
  let center := i.atMid q r u v w.t + j.atMid q u v r w.u + k.atMid q v r u w.v - pt m * xcap h r u v
  let error := radius a b c (xgrad i j k q m h s a b c)
    (xgrad j k i q m h s b c a) (xgrad k i j q m h s c a b)
  domain a && domain b && domain c &&
  divOK a b c && divOK b c a && divOK c a b &&
  rootOK s (plane 1 a b c * quarter) &&
  compareCos w.t r.lo u.lo v.lo &&
  compareCos w.u u.lo v.lo r.lo &&
  compareCos w.v v.lo r.lo u.lo &&
  decide (0 ≤ m ∧ 0 ≤ q+i.w ∧ 0 ≤ q+j.w ∧ 0 ≤ q+k.w ∧ L ≤ (center+error).lo)
end T31.Quad
