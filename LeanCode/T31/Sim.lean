module
meta import T31Reader
public import T31.Output
public import T31.Layout

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 5500000
set_option maxRecDepth 18000
abbrev31 "Sim.bin"
namespace T31.Search.Packed
noncomputable section
structure Sim extends Edit where
  m : Nat

def spM (w m x n : Nat) := ((x >>> n) &&& ones31 w)*m
def selM (w m n x : Nat) (f : Nat → Nat) := agg n (fun k => spM w m x k &&& f k)
def overM (w m x y : Nat) := (ones31 w ^^^ (((Words.guard w ||| y) - x) &&& Words.guard w) >>> 31)*m
def manyM (w m x : Nat) := nzM w m (peel w x)
theorem spEq (w : Nat) : spM w 4294967295 = sp w := by kernel_rfl
theorem selEq (w : Nat) : selM w 4294967295 = sel w := by kernel_rfl
theorem manyEq (w : Nat) : manyM w 4294967295 = many w := by kernel_rfl
theorem overEq (w : Nat) : overM w 4294967295 = over w := by kernel_rfl
namespace Sim
def wh (d : Sim) := selM d.w d.m 4 d.h (holes d.s)
def other (d : Sim) := agg 4 fun k => cut (holes d.s k) (spM d.w d.m d.h k)
def out (d : Sim) (v : Nat) := selM d.w d.m 31 v (rows d.s)
def back (d : Sim) (v : Nat) := selM d.w d.m 32 v (revs d.w d.s)
def nbr (d : Sim) (v : Nat) := d.out v ||| d.back v
def lt (d : Sim) := cut (d.out d.a) (d.back d.a) &&& d.wh
def rt (d : Sim) := cut (d.back d.b) (d.out d.b) &&& d.wh
def tri (d : Sim) := flipM d.w d.m (nzM d.w d.m (d.lt ^^^ d.rt))
def ad (d : Sim) := flipM d.w d.m (nzM d.w d.m (d.c &&& d.lt))
def bd (d : Sim) := flipM d.w d.m (nzM d.w d.m (d.c &&& d.rt))
def single (d : Sim) := cut d.wh ((d.a &&& flipM d.w d.m d.ad) ||| (d.b &&& flipM d.w d.m d.bd)) ||| d.c
def opened (d : Sim) := d.other ||| (d.single &&& flipM d.w d.m d.tri)
def put (d : Sim) (j : Nat) :=
  rows d.s j ||| (spM d.w d.m d.a j &&& d.b) ||| (spM d.w d.m d.b j &&& d.c) ||| (spM d.w d.m d.c j &&& d.a)
def putT (d : Sim) (j : Nat) :=
  revs d.w d.s j ||| (spM d.w d.m d.a j &&& d.c) ||| (spM d.w d.m d.b j &&& d.a) ||| (spM d.w d.m d.c j &&& d.b)

def L (d : Sim) : Nat → Nat
 | 4 => d.s.l4
 | 5 => d.s.l5
 | 6 => d.s.l6
 | 7 => d.s.l7
 | _ => 0

def D (d : Sim) := threshold (degree d.w d.s)
def U (d : Sim) := agg 31 (adj d.w d.s)
def L8 (d : Sim) (t : Tables31) := ones31 d.w * t.d8
def known (d : Sim) (t : Tables31) := agg 4 (fun k => d.L (k+4)) ||| d.L8 t
def missing (d : Sim) (t : Tables31) := cut d.U (d.known t)
def cap (d : Sim) (t : Tables31) : Nat → Nat
 | 6 => d.L 6 ||| (d.missing t &&& d.s.cap6)
 | 7 => d.L 7 ||| cut (d.missing t) d.s.cap6
 | g => d.L g
def full (d : Sim) (t : Tables31) :=
  d.L8 t ||| agg 4 (fun k => d.cap t (k+4) &&& d.D (k+4))
def tight (d : Sim) (t : Tables31) :=
  d.L8 t ||| agg 4 (fun k => d.cap t (k+4) &&& d.D (k+3))
def free (d : Sim) (t : Tables31) (g : Nat) :=
  overM d.w d.m (ones31 d.w * classCount t g) (count d.w (d.L g))
def close (d : Sim) (t : Tables31) :=
  d.other ||| d.full t ||| agg 4 (fun k =>
    (d.free t (k+4) &&& d.missing t &&& d.D (k+4)) &&&
     flipM d.w d.m (if k<3 then d.D (k+5) else 0))
def next (d : Sim) := (d.U + ones31 d.w) &&& Words.low d.w
def vacant (d : Sim) (t : Tables31) :=
  cut d.wh (d.a ||| d.b ||| d.nbr d.a ||| d.nbr d.b ||| d.tight t) ||| d.next
def skip (d : Sim) (t : Tables31) (endpt tip base : Nat) :=
  cut tip (d.nbr endpt ||| d.full t) &&& flipM d.w d.m (nzM d.w d.m (d.full t &&& endpt)) &&&
     nzM d.w d.m (base &&& d.close t)
def options (d : Sim) (t : Tables31) :=
  let both := flipM d.w d.m (nzM d.w d.m (d.full t &&& (d.a ||| d.b)))
  let v := (d.vacant t &&& both) ||| d.skip t d.a d.rt d.b ||| d.skip t d.b d.lt d.a
  mux d.tri d.lt (cut v (manyM d.w d.m (d.nbr d.a &&& d.nbr d.b)))

end Sim

theorem simOptions (d : Edit) (t : Tables31) : (Sim.mk d 4294967295).options t = d.options t := by
  kernel_rfl
end
end T31.Search.Packed
