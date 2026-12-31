module
public import T31.RootSpot
public import T31.WaveBounds

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane.Fix
open Cert T31.Face
noncomputable section

set_option maxRecDepth 8192
open Set
def validLen (t : Tables) (k : ℕ) := Nat.ble 51900000000 (at40 (t.mesh k) 0) &&
  Nat.ble (at40 (t.mesh k) 0) 106230000000

def fieldSpot (t : Tables) (g : QBGrid) (r x y z : ℕ) (D : I) :=
   let a := pointAt t.mesh x
   let b := pointAt t.mesh y
   let c := pointAt t.mesh z
   validLen t x && validLen t y && validLen t z &&
   allows D (read168 g.g.keys r) a b c &&
   checkSpin g 0 r D a b c && checkSpin g 1 r D b c a && checkSpin g 2 r D c a b

def tag104 (x y z : ℕ) :=
   Nat.add (Nat.add (Nat.add 68719476736 x) (Nat.mul y 4096)) (Nat.mul z 16777216)

def nameSpot (t : Tables) (g : QBGrid) (r x y z : ℕ) :=
   Nat.blt x 4096 && Nat.blt y 4096 && Nat.blt z 4096 && Nat.beq (tagAt g r) (tag104 x y z) &&
    fieldSpot t g r x y z (htI g r)
def checkSpot (t : Tables) (g : QBGrid) (r : ℕ) :=
  bindN (read168 (coordAt g 0) r) fun x => bindN (read168 (coordAt g 1) r) fun y =>
  bindN (read168 (coordAt g 2) r) fun z => nameSpot t g r x y z

theorem point_len {t : Tables} {k : ℕ} (u : validLen t k = true) :
    ExactSide (pointAt t.mesh k) (meshVal t k) := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp u
  exact point_side t k (Locations.real ⟨Nat.le_of_ble_eq_true a,Nat.le_of_ble_eq_true b⟩)

theorem tag_inj {x y z a b c : ℕ} (u : x<4096) (v : y<4096) (l : a<4096) (m : b<4096)
    (e : tag104 x y z = tag104 a b c) : x=a ∧ y=b ∧ z=c := by
  change 68719476736+x+y*4096+z*16777216 = 68719476736+a+b*4096+c*16777216 at e
  omega

theorem good_spots {t : Tables} {g : QBGrid} (u : ∀ r, r<g.g.n → checkSpot t g r = true) :
    SpotGeo t g := by
  intro r hr x y z hx hy hz eq
  have a := u r hr
  unfold checkSpot at a
  rw [show bindN = (fun x f => f x) from funext (fun x => funext (bind_eq x))] at a
  simp only [nameSpot,Bool.and_eq_true,Nat.blt_eq,Nat.beq_eq] at a
  obtain ⟨⟨⟨⟨v,w⟩,_⟩,s⟩,f⟩ := a
  have e : tagAt g r = tag104 x y z := eq
  obtain ⟨a0,a1,a2⟩ := tag_inj v w hx hy (s.symm.trans e)
  rw [a0,a1,a2] at f
  simp only [fieldSpot,Bool.and_eq_true] at f
  obtain ⟨⟨⟨⟨⟨⟨p,q⟩,l⟩,det⟩,s0⟩,s1⟩,s2⟩ := f
  have X := point_len p
  have Y := point_len q
  have Z := point_len l
  have B := allows_ok X.encl Y.encl Z.encl det
  have C := B.cycle
  have E := C.cycle
  exact ⟨B.supp,⟨a0,spin_ok X Y Z B.pos B.pd B.det s0⟩,⟨a1,spin_ok Y Z X C.pos C.pd C.det s1⟩,
    a2,spin_ok Z X Y E.pos E.pd E.det s2⟩

end
end T31.One.Lane.Fix
