module
public import T31.RackCheck
public import T31.FitSpan
@[expose] public section
noncomputable section
namespace G16.Zone
open Pane Toll G16.Bridge G16.Bridge.Markets G16.Production T31 T31.Axes T31.Rims T31.Words
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 22000

/-- Each address points to one of the compact colour blocks. The two
side maps point to registered intercepts in that block. -/
structure Planes where
  length : Nat
  abc : Nat
  offsets : Nat
  sides : Nat → Nat
  seek : Nat → Nat
def Planes.idx (p : Planes) (i j k : Nat) :=
  G16.Speed.field p.abc 8 (Nat.add (Nat.mul (Nat.add (Nat.mul i 5) j) 5) k)
def Planes.pos (p : Planes) (w d : Nat) := G16.Speed.field p.offsets 16 (Nat.add (Nat.mul w 2) d)
def Planes.side (p : Planes) (w d m : Nat) :=
  G16.Speed.field (p.sides (Nat.add (Nat.mul w 2) d)) 8 m

def entry (lines : List Line) (pos w k a b : Nat) (c : Int) :=
  match lines[pos]? with
  | none => false
  | some l => Nat.beq l.W w && Nat.beq l.k k && Nat.beq l.coeff a && Nat.beq l.degree b && decide (l.cost=c)
theorem listed {lines : List Line} {pos w k a b : Nat} {c : Int}
    (h : entry lines pos w k a b c=true) : (⟨w,k,a,b,c⟩ : Line) ∈ lines := by
  cases v : lines[pos]? with
  | none => simp [entry,v] at h
  | some l =>
    simp only [entry,v,Bool.and_eq_true,Nat.beq_eq,decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨x,y⟩,z⟩,u⟩,e⟩ := h
    rw [←x,←y,←z,←u,←e]
    exact List.mem_of_getElem? v

def alpha (h : Hue) (l z : Nat) :=
  Nat.sub (Nat.add (h.weight l) (Nat.mul z 10000)) 1000000
def centreLine (p : Planes) (h : Hue) (c : Colour) (b : Radials) (i j k l z : Nat) :=
  let v := query p.seek l j k z
  bif Nat.blt 0 v then
    let u := Nat.sub v 1
    let x := Nat.sub u c.start
    Nat.beq (Nat.add c.start x) u && Nat.blt x c.n &&
    Nat.ble 1000000 (Nat.add (h.weight l) (Nat.mul z 10000)) &&
    entry (b.lines true) u c.U x (alpha h l z) (Nat.add i 4) (h.cost l j k)
  else true
def flankLine (p : Planes) (h : Hue) (s : Pane.Sheet) (b : Radials) (w d i j k m : Nat) :=
  bif h.live i j k m then
    let c := s.colour w
    let x := p.side w d m
    let y := p.pos w d
    Nat.blt x (bif Nat.beq d 0 then c.m else c.r) &&
    entry (b.lines false) (Nat.add y x) (bif Nat.beq d 0 then c.B else c.D)
       x (h.weight m) (Nat.add i 4) (h.cost m j k)
  else true

def reflectCharge (h : Hue) (i j k : Nat) :=
  Lanes.every (fun o => decide (h.tax i j k o=h.tax i k j o)) h.size &&
  Lanes.every (fun l => bif h.live i j k l then
    h.live i k j l && decide (h.cost l j k=h.cost l k j) else true) 25
def used (p : Planes) (s : Pane.Sheet) (i j k : Nat) := Nat.blt (p.idx i j k) s.length
def angles (p : Planes) (h : Hue) (s : Pane.Sheet) (b : Radials) (i j k : Nat) :=
  let w := p.idx i j k
  reflectCharge h i j k &&
  (bif Nat.ble j k then
    (Lanes.every (fun l => bif h.live i j k l then
      used p s i j k && Lanes.every (centreLine p h (s.colour w) b i j k l) 256 else true) 25 &&
    (bif used p s i j k then
      Lanes.every (flankLine p h s b w 0 j i k) 25 &&
      Lanes.every (flankLine p h s b w 1 k i j) 25 else true))
   else true)

def many (n : Nat) (f : Nat → Nat → Nat → Bool) (i : Nat) :=
  Lanes.every (fun j => Lanes.every (f i j) n) n
theorem triple {n : Nat} {f : Nat → Nat → Nat → Bool} (h : Scope (many n f) 0 n)
    {i j k : Nat} (a : i<n) (b : j<n) (c : k<n) : f i j k=true :=
  lane (lane (h _ (Nat.zero_le _) a) _ b) _ c
def Angles (p : Planes) (h : Hue) (s : Pane.Sheet) (b : Radials) :=
  Scope (many h.size (angles p h s b)) 0 h.size
end G16.Zone
end
