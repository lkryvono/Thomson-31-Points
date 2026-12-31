module
public import T31.Alg16

@[expose] public section
set_option maxRecDepth 8192
namespace T31.Fix
open Speed
open Face (Jet Δ Δ_swap)
open Face.Chord
noncomputable section

def bi (A : Side) := (A.r.pp (oneI.s A.u.quart)).inv
def b1 (A : Side) := oneI.s (A.u.pp (exactI (Nat.add C 30000000000))).quart
def pj (A B D : Side) := ((dot D A B).xp (bi A)).neg
def hi (A B D : Side) (G : J) := ((dot A B D).xp A.r).xp G
def own (A : Side) (H : J) := oneI.s (H.xp A.r)
def off (A B D : Side) (H : J) :=
  let f := (b1 A).xp (bi A)
  let t := pj A B D
  ((((A.r.pp B.t).xp (bi A)).neg).s (t.m f)).s (t.m H)

variable {A B D : Side} {G H : J} {r s t : ℝ}

theorem Good.bi (a : Good A r) : Mem (Fix.bi A) (b r)⁻¹ :=
  (a.rmem.pp (one_mem.s a.len.quart)).inv
theorem Good.b1 (a : Good A r) : Mem (Fix.b1 A) (bp r) := by
  have t : Mem (exactI (Nat.add C 30000000000)) 3 := by
    have e : v (Nat.add C 30000000000) = 3 := by
      change v 288230406151711744 = 3
      norm_num [v,C,sc]
    exact e ▸ exact_mem _
  rw [bp,mul_comm (3:ℝ)]
  exact one_mem.s (a.len.pp t).quart

theorem Good.pj (a : Good A r) (y : Good B s) (z : Good D t) :
    Mem (Fix.pj A B D) (p r (Jet.dot.v s) (Jet.dot.v t)) := by
  rw [p,div_eq_mul_inv,neg_mul]
  exact ((z.dot a y).xp a.bi).neg
theorem Good.hi (a : Good A r) (y : Good B s) (z : Good D t)
    (g : Mem G (Δ (Jet.dot.v r) (Jet.dot.v s) (Jet.dot.v t))⁻¹) :
    Mem (Fix.hi A B D G) (h r (Jet.dot.v s) (Jet.dot.v t)) := by
  rw [h,div_eq_mul_inv,mul_comm r]
  exact ((a.dot y z).xp a.rmem).xp g
theorem Good.own (a : Good A r) {x y : ℝ} (f : Mem H (h r x y)) :
    Mem (Fix.own A H) (qi r x y) := by
  rw [qi,mul_comm]
  exact one_mem.s (f.xp a.rmem)
theorem Good.off (a : Good A r) (y : Good B s) (z : Good D t)
    (f : Mem H (h r (Jet.dot.v s) (Jet.dot.v t))) :
    Mem (Fix.off A B D H) (qj r (Jet.dot.v s) (Jet.dot.v t)) := by
  have u := a.pj y z
  rw [qj,div_eq_mul_inv,div_eq_mul_inv,neg_mul,neg_mul]
  exact ((((a.rmem.pp y.prod).xp a.bi).neg).s (u.mul (a.b1.xp a.bi))).s (u.mul f)

def qsHi (A B D : Side) (G : J) : Mark :=
  let H := hi A B D G
  (((own A H).a (off A B D H)).a (off A D B H)).top
def magHi (A B D : Side) (G : J) : Mark :=
  let H := hi A B D G
  (own A H).mag.add ((off A B D H).mag.add (off A D B H).mag)

theorem direct (a : Good A r) (y : Good B s) (z : Good D t)
    (g : Mem G (Δ (Jet.dot.v r) (Jet.dot.v s) (Jet.dot.v t))⁻¹) :
    High (qsHi A B D G) (qs r (Jet.dot.v s) (Jet.dot.v t)) ∧
    High (magHi A B D G) (|qi r (Jet.dot.v s) (Jet.dot.v t)| +
      |qj r (Jet.dot.v s) (Jet.dot.v t)| + |qj r (Jet.dot.v t) (Jet.dot.v s)|) := by
  have u := a.hi y z g
  have x := a.own u
  have v := a.off y z u
  rw [← h_swap] at u
  have w := a.off z y u
  rw [add_assoc]
  exact ⟨((x.add v).add w).top,x.mag.add (v.mag.add w.mag)⟩
end
end T31.Fix
