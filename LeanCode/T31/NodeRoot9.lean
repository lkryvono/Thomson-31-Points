module
public import T31.NodeChild9
@[expose] public section
namespace T31.Node
open Cert T31.One Lane
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

def unit81 : ℕ := ((1 <<< 648)-1)/((1 <<< 81)-1)
def unit9 : ℕ := ((1 <<< 72)-1)/((1 <<< 9)-1)
def preX (n : ℕ) := Nat.pred (Nat.shiftLeft 1 (Nat.mul 81 n))
def preY (n : ℕ) := Nat.mul unit81 (Nat.pred (Nat.shiftLeft 1 (Nat.mul 9 n)))
def preZ (n : ℕ) := Nat.mul (Nat.mul unit81 unit9) (Nat.pred (Nat.shiftLeft 1 n))

theorem prefix3 : ∀ (i j k : Fin 8) (n : Fin 9),
    let p := 81*i.val + 9*j.val + k.val
    ((preX n).testBit p = Nat.blt i n) ∧ ((preY n).testBit p = Nat.blt j n) ∧
      (preZ n).testBit p = Nat.blt k n := by decide +kernel

def strip (a : ℕ → ℕ) (s : Span9) (i : ℕ) :=
  Nat.xor (a (min 8 (s.hi - 8*i))) (a (min 8 (s.lo - 8*i)))
def roots (s t u : Span9) (i j k : ℕ) :=
  Nat.land (Nat.land (strip preX s i) (strip preY t j)) (strip preZ u k)

theorem strip1 {f : ℕ → ℕ} {e : ℕ} {r : Span9} {i : ℕ}
    (s : r.lo ≤ i) (t : i < r.hi)
    (test : ∀ n : Fin 9, (f n).testBit e = Nat.blt (i%8) n.val) :
    (strip f r (i/8)).testBit e = true := by
  let a : Fin 9 := ⟨min 8 (r.hi-8*(i/8)),by omega⟩
  let b : Fin 9 := ⟨min 8 (r.lo-8*(i/8)),by omega⟩
  change (f a ^^^ f b).testBit e = true
  rw [Nat.testBit_xor,test a,test b]
  have x : (i%8).blt a.val = true := Nat.blt_eq.mpr (by dsimp [a];omega)
  have y : (i%8).blt b.val = false := Bool.eq_false_iff.mpr (fun z => by
    have := Nat.blt_eq.mp z
    dsimp [b] at this
    omega)
  rw [x,y]
  rfl

theorem roots_ok (s t u : Span9) : Roots s t u (roots s t u) := by
  intro i j k a b c e f g
  let I : Fin 8 := ⟨i%8, by omega⟩
  let J : Fin 8 := ⟨j%8, by omega⟩
  let K : Fin 8 := ⟨k%8, by omega⟩
  have p := prefix3 I J K
  exact masked (masked (strip1 a b (fun n => (p n).1)) (strip1 c e (fun n => (p n).2.1)))
    (strip1 f g (fun n => (p n).2.2))

def fits9 (p : Span9) (d : Data) (i j : ℕ) :=
  let n := dir d i j / 2
  Nat.blt p.lo p.hi && Nat.ble p.hi 22 && Nat.ble (geometry d p.lo) (lo d n) &&
  Nat.ble (hi d n) (geometry d p.hi)

theorem fits9_ok {p d i j} (h : fits9 p d i j = true) : Span9.fits p d i j := by
  simp only [fits9,Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq] at h
  exact ⟨h.1.1.1,h.1.1.2,h.1.2,h.2⟩

theorem face9 {d : Data} {f : ℕ} {T : ℤ} {s t u : Span9}
    (test : (fits9 s d f 0 && fits9 t d f 1 && fits9 u d f 2) = true)
    (p : ∀ i j k, i<3 → j<3 → k<3 →
      Safe d (billP d f) (T/scale) ⟨0,i,j,k⟩ (roots s t u i j k)) :
    FaceBound d f T := by
  simp only [Bool.and_eq_true] at test
  exact face_of_roots (fits9_ok test.1.1) (fits9_ok test.1.2) (fits9_ok test.2) (roots_ok _ _ _) p

end
end T31.Node
