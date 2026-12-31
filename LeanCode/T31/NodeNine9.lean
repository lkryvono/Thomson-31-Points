module
public import T31.NodeBlock9
@[expose] public section
namespace T31.Node
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192

-- Three masks of CAPO5. Multiplication by a nine-term word is expressed
-- by shift and OR to remove integer carry side conditions on padding.
def twice9 (x a : Nat) := Nat.lor x (Nat.shiftLeft x a)
def nine9 (x s : Nat) : Nat :=
  force (twice9 x s) fun t =>
  force (twice9 t (2*s)) fun u =>
  Nat.lor (twice9 u (4*s)) (Nat.shiftLeft x (8*s))

def corners9 (a : Nat) : Nat :=
  force (twice9 a 1) fun x => force (twice9 x 9) fun y => twice9 y 81
def included9 (m w : Nat) := Nat.beq (Nat.land w m) m
theorem included9_ok {m w i : ℕ} (a : included9 m w = true) (b : m.testBit i = true) :
    w.testBit i = true := by
  have h := congrArg (fun t : ℕ => t.testBit i) (Nat.eq_of_beq_eq_true a)
  change (w &&& m).testBit i = m.testBit i at h
  simpa only [Nat.testBit_and,b,Bool.and_true] using h

theorem nine9_ok {n x i s : ℕ} (h : x.testBit n = true) (p : i < 9) :
    (nine9 x s).testBit (n+i*s) = true := by
  change ((twice9 (twice9 (twice9 x s) (2*s)) (4*s)) ||| (x <<< (8*s))).testBit _ = true
  rw [Nat.testBit_or,Bool.or_eq_true]
  by_cases q : i=8
  · right
    simp [q,Nat.testBit_shiftLeft,h]
  left
  have b := spread (s:=s) h (show i%2<2 by omega)
  have c := spread (s:=2*s) b (show i/2%2<2 by omega)
  have d := spread (s:=4*s) c (show i/4<2 by omega)
  rw [show n+i*s=n+i%2*s+i/2%2*(2*s)+i/4*(4*s) by
    rw [← Nat.mul_assoc (i/2%2),← Nat.mul_assoc (i/4),Nat.add_assoc n,Nat.add_assoc n,
      ← add_mul,← add_mul]
    congr 2
    omega]
  exact d

end T31.Node
