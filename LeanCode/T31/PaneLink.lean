module
public import T31.Pane13
@[expose] public section
noncomputable section
namespace G16.Box
open G16.Speed G16.Fix.G13 G16.Pane

structure Spot where
  a : Nat
  b : Nat
  c : Nat
  p : Row
namespace Spot
variable (t : Spot)
def spin : Spot := ⟨t.b,t.c,t.a,t.p.f,t.p.y,t.p.z,t.p.x⟩
def flip : Spot := ⟨t.a,t.c,t.b,t.p.f,t.p.x,t.p.z,t.p.y⟩
def same (x : Spot) :=
  Nat.beq t.a x.a && Nat.beq t.b x.b && Nat.beq t.c x.c &&
  Nat.beq t.p.f x.p.f && Nat.beq t.p.x x.p.x && Nat.beq t.p.y x.p.y && Nat.beq t.p.z x.p.z
def turn (j : Nat) :=
  bif Nat.beq j 0 then t else bif Nat.beq j 1 then t.spin else t.spin.spin
def perm (j : Nat) :=
  bif Nat.blt j 3 then t.turn j else t.flip.turn (j-3)
end Spot

def Tile.get (t : Tile) (j : Nat) : Spot :=
  ⟨t.axis j 0,t.axis j 1,t.axis j 2,G.get t.f j,G.get t.x j,G.get t.y j,G.get t.z j⟩
end G16.Box
namespace G16.Pane
open G16.Speed G16.Box G16.Core.Roof
namespace Frame
variable (f : Frame)
def loc (i : Nat) := field f.refs 32 i
def get (n i : Nat) : Spot :=
  let v := f.base+i/162
  ⟨i%162+f.shift,v%n,v/n,G.get f.f i,G.get f.x i,G.get f.y i,G.get f.z i⟩
def test (s : Store) (n b i : Nat) :=
  value (f.loc i) fun key =>
  Nat.beq key 4294967295 ||
    value (key/10368) fun k =>
    value (key/8%1296) fun j =>
    match s k with
    | ⟨r,o,x,y,z,w⟩ => Nat.blt k b && Nat.blt j r &&
        (f.get n i).same (((Tile.mk r o x y z w).get j).perm (key%8))
def scan (s : Store) (n b k m : Nat) :=
  Lanes.every (fun i => f.test s n b (k+i)) m
theorem append (s : Store) (n b k m t : Nat) (e : k+m=t) (l : f.scan s n b 0 k = true)
    (h : f.scan s n b k m = true) : f.scan s n b 0 t = true := by
  subst t
  induction m with
  | zero => exact l
  | succ m ih =>
    simp only [scan,Lanes.every,Bool.and_eq_true] at h ⊢
    exact ⟨ih h.1,by rw [Nat.zero_add]; exact h.2⟩
end Frame
def Matched (s : Store) (n b : Nat) (book : Book) (l u : Nat) :=
  ∀ i, l≤i → i<u → (book i).scan s n b 0 972 = true
theorem matched {s : Store} {n b : Nat} {f : Frame} (i k : Nat) (h : f.scan s n b 0 972 = true) :
    Matched s n b (fun _ => f) i k := fun _ _ _ => h
theorem gather {s : Store} {n b : Nat} {a d : Book} {l u : Nat} (m : Nat)
    (x : Matched s n b a l m) (y : Matched s n b d m u) :
    Matched s n b (combine m a d) l u := by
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
end G16.Pane
end
