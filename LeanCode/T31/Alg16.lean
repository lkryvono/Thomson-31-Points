module
public import T31.Part16

@[expose] public section
set_option maxRecDepth 8192
namespace T31.Fix
open Speed
open Face (Branch Jet)
noncomputable section

def High (x : Mark) (a : ℝ) := x.ok = true → a ≤ v x.code
def J.top (x : J) : Mark := ⟨x.i.h, x.ok⟩
def J.mag (x : J) : Mark := ⟨x.i.mag, x.ok⟩
def Mark.add (x y : Mark) := mk (plus x.code y.code) (x.ok && y.ok)
def Mark.twice (x : Mark) := x.add x
def Mark.inf (x y : Mark) := mk (mn x.code y.code) (x.ok && y.ok)
def Mark.cut (x : Mark) (n : ℕ) := mk (mx n x.code) x.ok
def Mark.clip (x : Mark) := x.cut C
def coeff (n t : ℕ) := input (iv n t)

variable {a b : ℝ} {x : J} {p q : Mark}
theorem Mem.top (h : Mem x a) : High x.top a := fun e => (h e).2
theorem Mem.mag (h : Mem x a) : High x.mag |a| := fun e => (h e).mag
theorem High.add (h : High p a) (g : High q b) : High (p.add q) (a+b) := by
  intro o
  simp only [Mark.add,Bool.and_eq_true] at o ⊢
  exact (add_le_add (h o.1) (g o.2)).trans (plus_hi ..)
theorem High.twice (h : High p a) : High p.twice (2*a) := by
  rw [two_mul]; exact h.add h
theorem High.inf (h : High p a) (g : High q a) : High (p.inf q) a := by
  intro o
  simp only [Mark.inf,Bool.and_eq_true,vn] at o ⊢
  exact le_min (h o.1) (g o.2)
theorem High.cut (n : ℕ) (h : High p a) : High (p.cut n) a := by
  intro o
  simp only [Mark.cut,vx] at o ⊢
  exact (h o).trans (le_max_right ..)
theorem High.clip (h : High p a) : High p.clip a := h.cut C
theorem High.mono (h : High p a) (l : b ≤ a) : High p b := fun o => l.trans (h o)

structure Cell (n : ℕ) (i : Branch) (r : ℝ) : Prop where
  φ : High (lit (at64 n 0)) (i.φ.dd r)
  β : Mem (coeff n 1) (i.β.dd r)
  μ : Mem (coeff n 3) (i.μ.dd r)
  μ2 : Mem (coeff n 5) ((i.μ.mul Jet.square).dd r)
  tr : High (lit (at64 n 7)) (i.tr.dd r)
  b0 : High (lit (at64 n 9)) (i.β.v r)
  m0 : Mem (coeff n 10) (i.μ.v r)

def algebra (x y z : ℕ) (a b c : Side) : Mark :=
  let s := b.u.a c.u
  let ij := (b.r.pp c.r).inv
  let rij := (a.u.pp a.r).inv
  let K := (lit (at64 x 0)).add ((coeff x 1).xp s).top
  let K := K.add ((lit (at64 y 9)).add (lit (at64 z 9))).twice
  let K := K.add (((coeff x 5).s ((coeff x 3).xp s)).xp ij).top
  let X := (((coeff y 10).xp b.r).s ((coeff z 10).xp c.r)).m (b.u.s c.u)
  (K.add ((X.xp rij).xp ij).top.twice).add (lit (at64 x 7))

variable {i j k : Branch} {l m n : ℕ} {r s t : ℝ} {A B D : Side}

theorem algebra_sound (x : Cell n i r) (y : Cell l j s) (z : Cell m k t)
    (a : Good A r) (b : Good B s) (c : Good D t) :
    High (algebra n l m A B D) (Face.P16.alg i j k r s t) := by
  have q := b.len.add c.len
  have ij := (b.rmem.pp c.rmem).inv
  have rij := (a.len.pp a.rmem).inv
  have K := ((x.φ.add (x.β.xp q).top).add (y.b0.add z.b0).twice).add
    (((x.μ2.s (x.μ.xp q)).xp ij).top)
  have f := ((y.m0.xp b.rmem).s (z.m0.xp c.rmem)).mul (b.len.s c.len)
  have g := (K.add ((f.xp rij).xp ij).top.twice).add x.tr
  unfold Face.P16.alg
  convert g using 1 <;> try rfl
  simp only [div_eq_mul_inv,mul_inv_rev,← pow_succ]
  ring

end
end T31.Fix
