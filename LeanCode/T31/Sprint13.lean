module
public import T31.Contract13

@[expose] public section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
namespace T31.Sprint
open Speed Words
noncomputable section

def spread (A : ℕ) : ℕ → ℕ
 | 0 => 0
 | k+1 => Nat.add (Nat.mul (G.get A k) (G.ones 162)) (Nat.shiftLeft (spread A k) 15552)
theorem spread_eq (A k : ℕ) : spread A k = Nat.mul (G.wide6 A k) (G.ones 162) := by
  induction k with
  | zero => change 0 = 0 * G.ones 162; rw [zero_mul]
  | succ k ih =>
    change G.get A k * G.ones 162 + (spread A k <<< 15552) = (G.get A k + (G.wide6 A k <<< 15552)) * G.ones 162
    rw [ih,Nat.shiftLeft_eq,Nat.shiftLeft_eq,Nat.add_mul,mul_right_comm _ (2^15552)]
    rfl
def fan (A : ℕ) :=
  let z := A + (A <<< 15552)
  z + ((z <<< 31104) + (z <<< 62208))
theorem fan_eq (A : ℕ) : fan A = G.replicateRows A 162 6 := by
  have t : G.strideOnes (96*162) 6 =
      (1+2^15552)+(1+2^15552)*2^31104+(1+2^15552)*2^62208 := by decide +kernel
  unfold fan G.replicateRows
  change _ = A * G.strideOnes (96*162) 6
  rw [t]
  simp only [Nat.shiftLeft_eq,Nat.add_eq,Nat.mul_add,Nat.mul_one,← Nat.mul_assoc,Nat.add_assoc]

def test (g : G.Geometry) (U rim L R X : Nat) : Nat → Bool
 | 0 => true
 | k+1 =>
   let block := field X 576 k
   let dest := spread block 6
   let base := Nat.add g.f (Nat.add L R)
   let left := Nat.add (Nat.mul (G.slope U k) g.x)
     (Nat.mul 10000000 (Nat.add base (Nat.mul (G.ones 972) (G.bias U k))))
   let right := Nat.mul 10000000 (Nat.add (Nat.add dest (Nat.mul G.H2 (G.ones 972))) (fan rim))
   G.narrow 6 block && G.allGE 972 left right && test g U rim L R X k
theorem test_eq (g : G.Geometry) (U rim L R X k : Nat) :
    test g U rim L R X k = G.proj g U rim L R X k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [test,G.proj,spread_eq,fan_eq,ih]

def ready (d : Page) :=
  (G.narrow 972 d.geom.f && G.narrow 972 d.geom.x && G.narrow 972 d.geom.y && G.narrow 972 d.geom.z) &&
  (G.narrow 162 d.O && G.narrow 972 d.L && G.narrow 972 d.R) &&
  (guarded d.U d.n && guarded d.B d.m && guarded d.C d.r) &&
  (G.env d.geom.y d.B d.L d.m && G.env d.geom.z d.C d.R d.r) &&
  test d.geom d.U d.O d.L d.R d.X d.n

theorem same : ready = Page.passes := by
  funext p
  simp only [ready,Page.passes,test_eq]
end
end T31.Sprint

-- The local theorem audit includes private lemmas.
