module
public import T31.Site13
public import T31.Faster

@[expose] public section
set_option maxRecDepth 8192
namespace T31.Fix.G13
open Speed
open Face (Branch Jet Δ)
noncomputable section

def point (n : ℕ) := corner n
def box (n : ℕ) := side (input (iv n 4))
def M (n : ℕ) := input ⟨at64 n 3,Nat.add (at64 n 3) 1⟩
def Jlow (x : J) : Mark := ⟨x.i.l,x.ok⟩
def part (n : ℕ) (a b c : Fix.Side) :=
  let q := b.u.a c.u
  let correction := ((a.u.s q).xp (M n)).xp (b.r.pp c.r).inv
  ((lit (at64 n 1)).sum (Jlow ((exactI (at64 n 2)).xp q))).sum (Jlow correction)

structure Knot (n : ℕ) (i : Branch) (r : ℝ) : Prop where
  coord : v (at64 n 0) = r
  φ : v (at64 n 1) ≤ i.φ.v r
  β : v (at64 n 2) ≤ i.β.v r
  μ : Mem (M n) (i.μ.v r)

variable {a b d : ℝ} {x : J} {i j k : Branch} {n l m : ℕ} {r s t : ℝ}

theorem jlow (h : Mem x a) : Low (Jlow x) a := fun e => (h e).1
theorem Knot.good (h : Knot n i r) : Good (point n) r := by
  rw [← h.coord]; exact (exact_mem _).side
theorem Knot.part (u : Knot n i r) (y : Knot l j s) (z : Knot m k t) :
    Low (G13.part n (point n) (point l) (point m)) (i.raw r s t) := by
  have q := y.good.len.add z.good.len
  have h : Low (lit (at64 n 1)) (i.φ.v r) := fun _ => u.φ
  have f := jlow ((exact_mem (at64 n 2)).xp q)
  have f' : Low (Jlow ((exactI (at64 n 2)).xp ((point l).u.a (point m).u))) (i.β.v r * (s^2+t^2)) :=
    fun e => (f e).trans (mul_le_mul_of_nonneg_right u.β (by positivity))
  have g := jlow (((u.good.len.s q).xp u.μ).xp (y.good.rmem.pp z.good.rmem).inv)
  rw [Branch.raw,sub_sub,div_eq_mul_inv,mul_comm (i.μ.v r)]
  exact (h.add f').add g

def val (n l m : ℕ) :=
  let a := point n
  let b := point l
  let c := point m
  (part n a b c).sum ((part l b a c).sum (part m c a b))

theorem Knot.val (u : Knot n i r) (y : Knot l j s) (z : Knot m k t) :
    Low (G13.val n l m) (i.raw r s t + j.raw s t r + k.raw t r s) := by
  have h := (u.part y z).add ((y.part u z).add (z.part u y))
  rw [← add_assoc,show j.raw s r t = j.raw s t r by unfold Branch.raw;ring] at h
  exact h
end
end T31.Fix.G13
