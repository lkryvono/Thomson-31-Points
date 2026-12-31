module
public import T31.NodeFlagConst9
public import T31.NodeNine9
@[expose] public section
namespace T31.Node
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192

def scatter9 (a : Nat) : Nat :=
  Nat.land (nine9 (Nat.land (nine9 (Nat.land (nine9 a 5103) kS1) 567) kS2) 63) ko729

def flags9 (a : Nat) := Nat.shiftLeft (scatter9 (corners9 a)) 63
def pass9 (a slack : Nat) := force (flags9 a) fun f => included9 f slack

theorem scatter9_ok {a i j k : ℕ} (x : i<9) (y : j<9) (z : k<9) (h : bit a i j k) :
    (scatter9 a).testBit (64*(81*i+9*j+k)) = true := by
  unfold bit at h
  obtain ⟨p,q,r⟩ := scatter_const ⟨i,x⟩ ⟨j,y⟩ ⟨k,z⟩
  have u := nine9_ok (s:=5103) h x
  rw [show 81*i+9*j+k+i*5103=5184*i+9*j+k by omega] at u
  have v := nine9_ok (s:=567) (masked u p) y
  rw [show 5184*i+9*j+k+j*567=5184*i+576*j+k by omega] at v
  have w := nine9_ok (s:=63) (masked v q) z
  rw [show 5184*i+576*j+k+k*63=64*(81*i+9*j+k) by omega] at w
  exact masked w r

theorem corners9_ok {a i j k x y z : ℕ} (h : bit a i j k)
    (u : x<2) (v : y<2) (w : z<2) : bit (corners9 a) (i+x) (j+y) (k+z) := by
  unfold bit at h
  have p := spread (s:=81) (spread (s:=9) (spread (s:=1) h w) v) u
  rw [show 81*i+9*j+k+z*1+y*9+x*81=81*(i+x)+9*(j+y)+(k+z) by omega] at p
  exact p

theorem pass9_ok {a i j k x y z slack : ℕ} (t : pass9 a slack = true)
    (hi : i<8) (hj : j<8) (hk : k<8) (h : bit a i j k)
    (u : x<2) (v : y<2) (w : z<2) :
    slack.testBit (64*(81*(i+x)+9*(j+y)+(k+z))+63) = true := by
  change included9 (flags9 a) slack = true at t
  apply included9_ok t
  have p := scatter9_ok (by omega) (by omega) (by omega) (corners9_ok h u v w)
  change (scatter9 (corners9 a) <<< 63).testBit _ = true
  rw [Nat.testBit_shiftLeft];simpa using p

end T31.Node
