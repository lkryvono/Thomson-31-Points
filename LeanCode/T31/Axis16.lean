module
public import T31.Div16

@[expose] public section
set_option maxRecDepth 8192
namespace T31.Fix
open Speed
open Face (Interval Branch Jet Δ Δ_rot)
open Face.Chord
noncomputable section

structure Tube (x : ℕ) (A : Side) (i : Branch) (X : Interval) : Prop where
  good : ∀ r ∈ X.pts, Good A r
  pos : ∀ r ∈ X.pts, 0<r
  short : ∀ r ∈ X.pts, (Jet.dot.v r)^2 < 1
  smooth : ∀ r ∈ X.pts, i.At r
  cell : ∀ r ∈ X.pts, Cell x i r

def Grams (X Y Z : Interval) (G : J) (d u : ℕ) :=
  ∀ r ∈ X.pts, ∀ s ∈ Y.pts, ∀ t ∈ Z.pts,
    let g := Δ (Jet.dot.v r) (Jet.dot.v s) (Jet.dot.v t)
    Root d u g ∧ Mem G g⁻¹

variable {X Y Z : Interval} {i j k : Branch} {x y z d u m e : ℕ} {A B D : Side} {G : J}
theorem Grams.rot (h : Grams X Y Z G d u) : Grams Y Z X G d u := by
  intro r hr s hs t ht
  dsimp only
  rw [Δ_rot]
  exact h t ht r hr s hs

def axnum (m e : ℕ) (q o : Mark) :=
  Mark.add ⟨upper m q.code,q.ok⟩ ⟨upper e o.code,o.ok⟩

def K (x y z : ℕ) (A B D : Side) (G : J) (d u m e : ℕ) :=
  let q := (qsHi A B D G).inf (corr A B D G)
  let a := magHi A B D G
  let num : Mark := axnum m e q a
  (algebra x y z A B D).add (num.divide d (mn Speed.S (u+1)))

private theorem num_hi (m e : ℕ) (q o : Mark) :
    High (axnum m e q o)
      (v m*v q.code+v e*v o.code) := by
  have u : High ⟨upper m q.code,q.ok⟩ (v m*v q.code) := fun _ => prod_hi m q.code
  have t : High ⟨upper e o.code,o.ok⟩ (v e*v o.code) := fun _ => prod_hi e o.code
  exact u.add t

theorem axis_sound (a : Tube x A i X) (b : Tube y B j Y) (c : Tube z D k Z)
    (h : Grams X Y Z G d u) (ok : (K x y z A B D G d u m e).ok = true) :
    Face.P16.Axis i j k X Y Z (v m) (v e) (v (K x y z A B D G d u m e).code) := by
  refine ⟨a.smooth,?_⟩
  intro r hr s hs t ht
  obtain ⟨g,f⟩ := h r hr s hs t ht
  have l := a.good r hr
  have p := b.good s hs
  have w := c.good t ht
  have val := algebra_sound (a.cell r hr) (b.cell s hs) (c.cell t ht) l p w
  obtain ⟨u1,u2⟩ := direct l p w f
  have u3 := u1.inf (corrected l p w f (a.pos _ hr) (a.short _ hr) g.1)
  let q := (qsHi A B D G).inf (corr A B D G)
  let o := magHi A B D G
  let num : Mark := (axnum m e q o)
  have numHi : High num (v m*v q.code+v e*v o.code) :=
    num_hi m e q o
  have last := val.add (numHi.divide g.2.1 g.2.2.1 (g.upper (b.short s hs)))
  have l0 : (algebra x y z A B D).ok = true ∧ q.ok = true ∧ o.ok = true := by
    simp only [K,axnum,Mark.add,Mark.divide,Bool.and_eq_true] at ok
    exact ⟨ok.1,ok.2.1.1⟩
  exact ⟨a.pos _ hr,b.pos _ hs,c.pos _ ht,a.short _ hr,b.short _ hs,c.short _ ht,g.1,
    Face.P16.alg i j k r s t,_,_,le_rfl,u3 l0.2.1,u2 l0.2.2,last ok⟩
end
end T31.Fix
