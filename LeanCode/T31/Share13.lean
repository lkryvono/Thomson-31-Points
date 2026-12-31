module
public import T31.Matrix13

@[expose] public section
set_option maxRecDepth 8192
namespace T31.Words
open Speed CAP
noncomputable section

def slope (u : ℕ) : ℝ := (u:ℝ)-100
def requested (u : ℕ) : ℝ := (u:ℝ)-100000000
def left (a v y : ℕ) := 100000000+a*v-y
def right (a u y : ℕ) := y-(100000000+a*u)
def den (u v : ℕ) := 3000000*(v-u)
def fee (a R z D P : ℝ) := (a*R+z*D)/3000000 + P
def point (a z : ℕ) := 100*a+z

theorem interpolate {a u v y z cost : ℕ} {R D J K U P : ℝ}
    (hu : 100000000+a*u ≤ y) (hv : y ≤ 100000000+a*v) (lt : u < v)
    (j : J ≤ R + slope u*D) (k : K ≤ R + slope v*D)
    (q : (den u v:ℝ)*(U-P+cost) ≤ (left a v y:ℝ)*J+(right a u y:ℝ)*K)
    (e : ((y:ℝ)-point a z)*D ≤ 3000000*cost) :
    U ≤ fee a R (requested z) D P := by
  let t := (y:ℝ)-100000000-(a:ℝ)*100
  have x : (100000000:ℝ)+a*u ≤ (y:ℝ) := by exact_mod_cast hu
  have m : (y:ℝ) ≤ 100000000+(a:ℝ)*v := by exact_mod_cast hv
  have g : (u:ℝ) < v := by exact_mod_cast lt
  apply blend (y:=t) (cost:=cost) _ _ _ j k
  · rw [den,left,right,Nat.cast_mul,Nat.cast_sub lt.le,Nat.cast_sub hv,Nat.cast_sub hu] at q
    push_cast at q
    unfold t slope
    linarith only [q]
  · unfold point at e
    push_cast at e
    unfold t requested
    linarith only [e]
  · unfold slope t;linarith
  · unfold slope t;linarith
  · unfold slope;linarith

def mix (J K U P a u v y cost : ℕ) :=
  let l := left a v y
  let r := right a u y
  let d := den u v
  (Nat.blt u v && Nat.ble (100000000+a*u) y && Nat.ble y (100000000+a*v)) &&
  (G.narrow 2304 J && G.narrow 2304 K && G.narrow 2304 U && G.narrow 2304 P) &&
  guard l r d cost && Words.compare J K U P l r d cost

theorem mix_sound {J K U P a u v y cost z i : ℕ} {R D : ℝ}
    (h : mix J K U P a u v y cost = true) (hi : i<2304)
    (j : money (G.get J i) ≤ R + slope u*D) (k : money (G.get K i) ≤ R + slope v*D)
    (e : ((y:ℝ)-point a z)*D ≤ 3000000*cost) :
    money (G.get U i) ≤ fee a R (requested z) D (money (G.get P i)) := by
  simp only [mix,Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨l,p⟩,q⟩,⟨⟨m,n⟩,r⟩,s⟩,g⟩,c⟩ := h
  exact interpolate p q l j k (compare_sound (small_of m) (small_of n) (small_of r) (small_of s) g c i hi) e
end
end T31.Words
