module
meta import T31Reader
public import T31.Layout

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.Search.Packed

def bump (used change : Nat) (old : Nat → Nat) (g : Nat) :=
  old g ||| (change &&& (if g=3 then used else old (g-1)))

structure Sweep where
  lab : Nat → Nat
  rem : Nat
  top : Nat
  bad : Nat

namespace Edit

def fresh (d : Edit) := nz d.w (d.next &&& d.c)
def split (d : Edit) := d.ad &&& d.bd &&& flip d.w d.fresh
def used (d : Edit) := d.U ||| d.c
def oneMore (d : Edit) :=
  d.a &&& d.ad ||| (d.b &&& d.bd) ||| (cut d.c d.fresh &&& (d.ad ||| d.bd))
def twoMore (d : Edit) := d.c &&& d.split
def D1 (d : Edit) := bump d.used d.oneMore d.D
def D2 (d : Edit) := bump d.used d.twoMore d.D1

def A (d : Edit) := d.nbr d.a ||| d.c
def B (d : Edit) := d.nbr d.b ||| d.c
def C (d : Edit) := d.nbr d.c ||| (d.a ||| d.b)
def badPair (d : Edit) (u v : Nat) := three d.w (u &&& v)
def cross (d : Edit) (u point : Nat) :=
  let n := d.nbr (cut (u &&& d.C) point)
  d.badPair n u ||| d.badPair n d.C
def pairs (d : Edit) :=
  d.badPair d.A d.B ||| d.badPair d.A d.C ||| d.badPair d.B d.C |||
  (d.ad &&& d.cross d.A d.b) ||| (d.bd &&& d.cross d.B d.a)

def unknown (d : Edit) (t : Tables31) := d.missing t ||| (d.fresh &&& d.c)
def closed (d : Edit) (t : Tables31) := cut (d.unknown t) d.opened
def closure (d : Edit) (t : Tables31) (g : Nat) :=
  cut (d.closed t &&& d.D2 g) (if g<7 then d.D2 (g+1) else 0)
def initial (d : Edit) (t : Tables31) (g : Nat) := d.L g ||| d.closure t g
def remaining (d : Edit) (t : Tables31) (g : Nat) :=
  over d.w (ones31 d.w * classCount t g) (count d.w (d.initial t g))
def lower (d : Edit) (t : Tables31) (g : Nat) :=
  agg (g-4) (fun k => d.remaining t (k+4) &&& flip d.w (d.D2 (k+5)))
def need (d : Edit) (t : Tables31) (u : Sweep) (g : Nat) :=
  cut (u.rem &&& u.top &&& d.remaining t g) (d.lower t g)

def firstBad (d : Edit) (t : Tables31) :=
  let floor := d.L8 t ||| d.opened ||| agg 4 (fun k => d.L (k+4) &&& d.D2 (k+4))
  d.pairs ||| (d.oneMore &&& d.D 7) ||| (d.twoMore &&& d.D1 7) |||
    cut (d.known t) floor ||| cut (d.closed t) (d.D2 4)
def init (d : Edit) (t : Tables31) : Sweep :=
  ⟨d.initial t,cut (d.unknown t) (d.closed t),Words.rep d.w,d.firstBad t⟩

def advance (d : Edit) (t : Tables31) (u : Sweep) (g : Nat) : Sweep :=
  let add := d.need t u g
  let label := u.lab g ||| add
  let pop := count d.w label
  let total := ones31 d.w * classCount t g
  let bad := if g<7 then u.bad ||| (add &&& d.D2 (g+1)) else u.bad
  ⟨(fun k => if k=g then label else u.lab k), cut u.rem add, cut u.top (over d.w total pop),
    bad ||| over d.w pop total⟩
def finish (d : Edit) (t : Tables31) :=
  d.advance t (d.advance t (d.advance t (d.advance t (d.init t) 7) 6) 5) 4
def ceiling (d : Edit) (t : Tables31) :=
  (d.s.cap6 ||| cut (d.c &&& d.fresh) (d.free t 7)) &&& (d.finish t).rem
def reject (d : Edit) (t : Tables31) :=
  let u := d.finish t
  u.bad ||| (u.rem &&& u.top) ||| (flip d.w (nz d.w d.opened) &&& nz d.w (d.used ^^^ Words.low d.w))
def tried (d : Edit) := nz d.w d.c
def dead (d : Edit) (t : Tables31) := d.tried &&& nz d.w (d.reject t &&& Words.low d.w)
def live (d : Edit) (t : Tables31) := cut d.tried (d.dead t)
def cont (d : Edit) (t : Tables31) (code : Nat) :=
  cut (d.live t) (sp d.w code 4 ||| sp d.w code 5)

end Edit
end T31.Search.Packed
