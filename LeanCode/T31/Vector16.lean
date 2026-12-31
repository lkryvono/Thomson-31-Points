module
public import T31.Route16

@[expose] public section
set_option maxRecDepth 8192
namespace T31.Lanes
open Speed CAP
noncomputable section

/-- False selects an edge table. True selects foldf. -/
def pay (folded : Bool) (N W x j k : ℕ) :=
  if folded then extra N x j k else cash N W x j k
def bias (folded : Bool) : ℕ := if folded then 0 else 68719476736
def inputOK (folded : Bool) (N W T n : ℕ) :=
  ∀ j, j<3 → ∀ i<n, if folded then InFold (row T i) j else InRange N W (row T i) j
def toAxis (z : Pilot.F.Axis) : F.Axis := ⟨z.w,z.d₀,z.d₁,z.d₂⟩
def axis (folded : Bool) (N W n T j : ℕ) :=
  if folded then toAxis (Pilot.F.axis N W n T j) else F.axis N W n T j
def shared (folded : Bool) (N W V B n T : ℕ) : F.Shared :=
  ⟨axis folded N W n T 0,axis folded N W n T 1,axis folded N W n T 2,F.col n T 0 48,n,V,B⟩
def cost (folded : Bool) (g : F.Shared) (b : ℕ) :=
  let loss := at64 g.B (Nat.add 2 (Nat.mul 3 b))
  Nat.mul Speed.S (Nat.add g.vec (Nat.mul (F.ones g.n)
    (Nat.add (Nat.sub (Nat.mul 4 C) (bias folded)) loss)))

variable {f : Bool} {N W n T j k : ℕ}
theorem weights (h : inputOK f N W T n) (hj : j<3) :
    (axis f N W n T j).w = packSum 96 n (fun i => wtAt W (row T i) j) := by
  cases f <;> simp only [axis,toAxis,ite_true,ite_false,Bool.false_eq_true]
  · exact weightAt hj (h j hj)
  · exact weightFold (N:=N) (W:=W) hj (h j hj)
theorem toAxis_fee (x : Pilot.F.Axis) (k : ℕ) : (toAxis x).fee k = x.fee k := rfl
theorem iteFee {a b : F.Axis} {c d : ℕ → ℕ} (f : Bool)
    (u : f=true → a.fee k = packSum 96 n c)
    (v : f=false → b.fee k = packSum 96 n d) :
    (if f then a else b).fee k = packSum 96 n (fun i => if f then c i else d i) := by
  cases f
  · exact v rfl
  · exact u rfl

theorem fees (h : inputOK f N W T n) (hj : j<3) (hk : k<3) :
    (axis f N W n T j).fee k = packSum 96 n (fun i => pay f N W (row T i) j k) := by
  unfold axis pay
  apply iteFee f (c:=fun i => extra N (row T i) j k) (d:=fun i => cash N W (row T i) j k)
  · intro e; subst f
    rw [toAxis_fee]
    exact feeFold hj hk (h j hj)
  · intro e; subst f
    exact feeAt hj hk (h j hj)

def gross (v a b c e g h : ℕ) :=
  Speed.S*(at64 v 2 + (a+(b+c))) + (at64 v 3*e + (at64 v 4*g + at64 v 5*h))
def need (f : Bool) (x l : ℕ) := Speed.S*(word x + (4*C-bias f+l))
def tier (i : ℕ) := i%3
def mid (i : ℕ) := i/3%3
def top (i : ℕ) := i/9
def pt (V i : ℕ) := field V 384 i
def penalty (B b : ℕ) := at64 B (2+3*b)
def value (f : Bool) (N W V i x : ℕ) :=
  gross (pt V i) (pay f N W x 0 (tier i)) (pay f N W x 1 (mid i))
    (pay f N W x 2 (top i)) (wtAt W x 0) (wtAt W x 1) (wtAt W x 2)

theorem vertexEq (v : ℕ) (a b c d e g : ℕ → ℕ) (n : ℕ) :
    Speed.S * (F.ones n * at64 v 2 + (packSum 96 n a + (packSum 96 n b + packSum 96 n c))) +
    (at64 v 3 * packSum 96 n d + (at64 v 4 * packSum 96 n e + at64 v 5 * packSum 96 n g)) =
    packSum 96 n (fun i => gross v (a i) (b i) (c i) (d i) (e i) (g i)) := by
  rw [times_ones]
  simp only [← packSum_add,← packSum_mul,gross]

theorem vertexRaw (g : F.Shared) (i : ℕ) :
    F.vertexAll g i =
    Speed.S * (F.ones g.n * at64 (pt g.V i) 2 + (g.x.fee (tier i) +
      (g.y.fee (mid i) + g.z.fee (top i)))) +
    (at64 (pt g.V i) 3 * g.x.w + (at64 (pt g.V i) 4 * g.y.w + at64 (pt g.V i) 5 * g.z.w)) := rfl

theorem packed_value (h : inputOK f N W T n) (V B i : ℕ) (hi : i<27) :
    F.vertexAll (shared f N W V B n T) i = packSum 96 n (fun k => value f N W V i (row T k)) := by
  rw [vertexRaw]
  simp only [shared]
  rw [fees h (by decide : 0<3) (by unfold tier; omega),
    fees h (by decide : 1<3) (by unfold mid; omega),fees h (by decide : 2<3) (by unfold top; omega),
    weights h (by decide : 0<3),weights h (by decide : 1<3),weights h (by decide : 2<3)]
  unfold value; exact vertexEq _ _ _ _ _ _ _ _

theorem costRaw (g : F.Shared) (b : ℕ) :
    cost f g b = Speed.S*(g.vec+F.ones g.n*(4*C-bias f+penalty g.B b)) := rfl

theorem packed_cost (f : Bool) (N W V B n T b : ℕ) :
    cost f (shared f N W V B n T) b = packSum 96 n (fun k => need f (row T k) (penalty B b)) := by
  rw [costRaw]
  simp only [shared]
  rw [col _ (show 0+48≤96 by decide),times_ones,← packSum_add,← packSum_mul]
  rfl
end
end T31.Lanes
