module
public import T31.Pane13
@[expose] public section
noncomputable section
namespace G16.Chord
open Speed Pane
def slope (t : Nat) := field t 32 0
def height (t : Nat) := Nat.shiftRight (field t 608 0) 32
def count (t : Nat) := Nat.shiftRight (field t 616 0) 608
def tail (t : Nat) := Nat.shiftRight t 616
def point (d : Star.Page) (t : Nat) :=
  let base := Nat.add d.geom.f (Nat.add d.L d.R)
  let left := Nat.add (Nat.mul (slope t) d.geom.x)
    (Nat.mul 10000000 (Nat.add base (Nat.mul (G.ones 972) G.H)))
  let right := Nat.mul 10000000
    (Nat.add (Nat.add (Star.spread (height t) 6) (Nat.mul G.H2 (G.ones 972))) (Star.fan d.O))
  G.narrow 6 (height t) && G.allGE 972 left right
def cmp (U X u v A B k : Nat) :=
  let w := G.slope U k
  let D := Nat.sub v u
  let x := field X 576 k
  Nat.ble u w && Nat.ble w v && G.narrow 6 x &&
   G.allGE 6 (Nat.add (Nat.add (Nat.mul (Nat.sub v w) A) (Nat.mul (Nat.sub w u) B))
    (Nat.mul (G.ones 6) (Nat.mul D (G.bias U k))))
    (Nat.mul D (Nat.add x (Nat.mul (G.ones 6) G.H)))
def run (d : Star.Page) : Nat → Nat → Nat → Bool
  | 0,i,t => Nat.beq i d.n && point d t
  | m+1,i,t =>
    let z := tail t
    Nat.blt (slope t) (slope z) && point d t &&
    Lanes.every (fun j => cmp d.U d.X (slope t) (slope z) (height t) (height z) (i+j)) (count t) &&
    run d m (i+count t) z
def ready (d : Star.Page) (a : Nat) :=
  (G.narrow 972 d.geom.f && G.narrow 972 d.geom.x && G.narrow 972 d.geom.y && G.narrow 972 d.geom.z) &&
  (G.narrow 162 d.O && G.narrow 972 d.L && G.narrow 972 d.R) &&
  (Star.guarded d.U d.n && Star.guarded d.B d.m && Star.guarded d.C d.r) &&
  (G.env d.geom.y d.B d.L d.m && G.env d.geom.z d.C d.R d.r) &&
  run d (field a 8 0) 0 (Nat.shiftRight a 8)
def check (v : Frame) (s : Sheet) (w h : Inputs) :=
  Lanes.every (fun i =>
    let c := s.colour i
    let x := v.line s w i
    G.narrow (6*c.n) x.X &&
      ready ((v.spec c).page (v.geo s) x) (h i)) s.length
def Paid (v : Frame) (s : Sheet) := ∃ w h, check v s w h = true
def Done (s : Sheet) (b : Book) (l u : Nat) := ∀ j, l≤j → j<u → Paid (b j) s
theorem one {s : Sheet} {v : Frame} (i k : Nat) (h : Paid v s) :
    Done s (fun _ => v) i k := fun _ _ _ => h
theorem connect {s : Sheet} {a b : Book} {l u : Nat} (m : Nat) (x : Done s a l m)
    (y : Done s b m u) : Done s (combine m a b) l u := by
  intro i h t
  unfold combine
  cases e : Nat.blt i m
  · have g : m ≤ i := by
      by_cases z : i<m
      · have := Nat.blt_eq.mpr z
        simp [e] at this
      · omega
    exact y _ g t
  · exact x _ h (Nat.blt_eq.mp e)
end G16.Chord
