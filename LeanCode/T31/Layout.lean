module
meta import T31Reader
public import T31.Edit
public import T31.Peel
public import T31.Population

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
namespace T31.Search.Packed
namespace Edit

def L (d : Edit) : Nat → Nat
 | 4 => d.s.l4
 | 5 => d.s.l5
 | 6 => d.s.l6
 | 7 => d.s.l7
 | _ => 0

def D (d : Edit) := threshold (degree d.w d.s)
def U (d : Edit) := agg 31 (adj d.w d.s)
def L8 (d : Edit) (t : Tables31) := ones31 d.w * t.d8
def known (d : Edit) (t : Tables31) := agg 4 (fun k => d.L (k+4)) ||| d.L8 t
def missing (d : Edit) (t : Tables31) := cut d.U (d.known t)
def cap (d : Edit) (t : Tables31) : Nat → Nat
 | 6 => d.L 6 ||| (d.missing t &&& d.s.cap6)
 | 7 => d.L 7 ||| cut (d.missing t) d.s.cap6
 | g => d.L g
def full (d : Edit) (t : Tables31) :=
  d.L8 t ||| agg 4 (fun k => d.cap t (k+4) &&& d.D (k+4))
def tight (d : Edit) (t : Tables31) :=
  d.L8 t ||| agg 4 (fun k => d.cap t (k+4) &&& d.D (k+3))
def free (d : Edit) (t : Tables31) (g : Nat) :=
  over d.w (ones31 d.w * classCount t g) (count d.w (d.L g))
def close (d : Edit) (t : Tables31) :=
  d.other ||| d.full t ||| agg 4 (fun k =>
    (d.free t (k+4) &&& d.missing t &&& d.D (k+4)) &&&
     flip d.w (if k<3 then d.D (k+5) else 0))
def next (d : Edit) := (d.U + ones31 d.w) &&& Words.low d.w
def vacant (d : Edit) (t : Tables31) :=
  cut d.wh (d.a ||| d.b ||| d.nbr d.a ||| d.nbr d.b ||| d.tight t) ||| d.next
def skip (d : Edit) (t : Tables31) (endpt tip base : Nat) :=
  cut tip (d.nbr endpt ||| d.full t) &&& flip d.w (nz d.w (d.full t &&& endpt)) &&&
     nz d.w (base &&& d.close t)
def options (d : Edit) (t : Tables31) :=
  let both := flip d.w (nz d.w (d.full t &&& (d.a ||| d.b)))
  let v := (d.vacant t &&& both) ||| d.skip t d.a d.rt d.b ||| d.skip t d.b d.lt d.a
  mux d.tri d.lt (cut v (many d.w (d.nbr d.a &&& d.nbr d.b)))

end Edit
end T31.Search.Packed
