module
public import T31.NodePlaced10
@[expose] public section
namespace T31.Node
open T31.One Lane Lane.Form Cert T31.Face
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def reverse10 (a : Fees ℝ) : Fees ℝ := ⟨a.offset,a.halfW,a.v,a.u,a.z⟩
def fee10 (d : Data) (f i : ℕ) (odd : Bool) (x : ℝ) :=
  let a := fees d (dir d f i) x
  if odd then reverse10 a else a
def price10 (d : Data) (f a b c : ℕ) (odd : Bool) : Surface := fun x y z =>
  bill (fee10 d f a odd x) (fee10 d f b odd y) (fee10 d f c odd z)
    (weight d f a) (weight d f b) (weight d f c) x y z

theorem rev10 (a : Fees ℝ) (x y z : ℝ) (w : ℕ) :
    (point (reverse10 a) x z y).cost w = (point a x y z).cost w := by
  have E : (angOwn z y).v x = (angOwn y z).v x :=
    swap_ang (Jet.dot.v x) (Jet.dot.v z) (Jet.dot.v y)
  dsimp only [point,TilePoint.cost,reverse10]
  rw [E,rev_det x z y,cosE_swap x z y]
  ring

variable {d : Data} {f a b c i j k : ℕ} {s t u : Span9} {T : ℝ} {odd : Bool}

theorem price10_turn (x y z : ℝ) :
    price10 d f b c a odd y z x = price10 d f a b c odd x y z := by
  unfold price10 Form.bill
  ring

theorem price10_swap (x y z : ℝ) :
    price10 d f b a c true y x z = price10 d f a b c false x y z := by
  simp only [price10,Form.bill,fee10,if_true,Bool.false_eq_true,if_false,rev10]
  ring

def Select10 (s : Span9) (i p : ℕ) := s.lo ≤ p ∧ p < s.hi ∧ p/8=i
def Root10 (d : Data) (F : Surface) (T : ℝ) (s t u : Span9) (i j k : ℕ) :=
  ∀ p q r, Select10 s i p → Select10 t j q → Select10 u k r →
    CellSafe (axis d 0 i (p%8)) (axis d 0 j (q%8)) (axis d 0 k (r%8)) F T

theorem root10 {F : Surface} (h : Safe d F T ⟨0,i,j,k⟩ (roots s t u i j k)) :
    Root10 d F T s t u i j k := by
  intro p q r x y z
  have a := roots_ok s t u p q r x.1 x.2.1 y.1 y.2.1 z.1 z.2.1
  rw [x.2.2,y.2.2,z.2.2] at a
  exact h _ _ _ (by omega) (by omega) (by omega) a

theorem turn10 (h : Root10 d (price10 d f b c a odd) T t u s j k i) :
    Root10 d (price10 d f a b c odd) T s t u i j k := by
  intro p q r l m n x y z X Y Z dom
  exact (h q r p m n l y z x Y Z X dom.rot).trans_eq (price10_turn x y z)

theorem swap10 (h : Root10 d (price10 d f b a c true) T t s u j i k) :
    Root10 d (price10 d f a b c false) T s t u i j k := by
  intro p q r l m n x y z X Y Z dom
  exact (h q p r m l n y x z Y X Z dom.swap).trans_eq (price10_swap x y z)

theorem face10 {tgt : ℤ}
    (test : (fits9 s d f 0 && fits9 t d f 1 && fits9 u d f 2) = true)
    (p : ∀ i j k, i<3 → j<3 → k<3 →
      Root10 d (price10 d f 0 1 2 false) (tgt/scale) s t u i j k) : FaceBound d f tgt := by
  simp only [Bool.and_eq_true] at test
  have sx := fits9_ok test.1.1
  have sy := fits9_ok test.1.2
  have sz := fits9_ok test.2
  intro x y z hx hy hz dom
  obtain ⟨i,a,b,X⟩ := Span9.locate sx hx
  obtain ⟨j,c,e,Y⟩ := Span9.locate sy hy
  obtain ⟨k,g,l,Z⟩ := Span9.locate sz hz
  have U := sx.2.1
  have V := sy.2.1
  have W := sz.2.1
  exact p (i/8) (j/8) (k/8) (by omega) (by omega) (by omega)
    i j k ⟨a,b,rfl⟩ ⟨c,e,rfl⟩ ⟨g,l,rfl⟩ x y z X Y Z dom

end
end T31.Node
