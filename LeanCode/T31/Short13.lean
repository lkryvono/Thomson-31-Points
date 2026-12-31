module
public import T31.Share13
public import T31.Cycle13

@[expose] public section
set_option maxRecDepth 8192
namespace T31.Words
open Speed CAP Lanes
noncomputable section

def pick (a W z : ℕ) :=
  mx (100000000+a*at64 W 0) (mn (point a z) (100000000+a*at64 W 6))
def tax (q r : ℕ) := above (21*(mx q r-mn q r)) 2
def sectionOK (J K U Sp a u v y p : ℕ) : Prop :=
  y = p ∧ a*u<a*v ∧ 100000000+a*u ≤ y ∧ y ≤ 100000000+a*v ∧
  G.narrow 2304 U = true ∧ G.narrow 2304 J = true ∧ G.narrow 2304 K = true ∧
  G.allGE 2304 ((left a v y*J+right a u y*K) + den u v*Sp)
    (den u v*U+G.ones 2304*((a*v-a*u)*G.H + den u v*tax p y)) = true

variable {T M W Z a L Sp k n u v y p J K U : ℕ}
theorem small_section (h : sectionOK J K U Sp a u v y p) : Small 2304 U :=
  small_of h.2.2.2.2.1

theorem section_mix (h : sectionOK J K U Sp a u v y p)
    (g : guard (left a v p) (right a u p) (den u v) 0 = true)
    (q : G.narrow 2304 Sp = true) :
    mix J K U Sp a u v p 0 = true := by
  obtain ⟨rfl,d,f,e,r,l,m,c⟩ := h
  have b : u<v := lt_of_not_ge (fun z => d.not_ge (Nat.mul_le_mul_left _ z))
  have s : a*v-a*u = left a v y+right a u y := by unfold left right; omega
  rw [s,show tax y y = 0 by simp [tax,mx,mn,Nat.sub_eq,above]] at c
  simp only [mix,Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq]
  exact ⟨⟨⟨⟨⟨b,f⟩,e⟩,⟨⟨l,m⟩,r⟩,q⟩,g⟩,c⟩

def narrowMix (W Z a L k : ℕ) :=
  let j := field L 8 k
  let y := point a (at64 Z k)
  let u := at64 W j
  let v := at64 W (j+1)
  guard (left a v y) (right a u y) (den u v) 0

def sectionAt (T M W Z a L Sp k : ℕ) :=
  let j := field L 8 k
  let z := at64 Z k
  j<6 ∧ sectionOK (G.mat T j) (G.mat T (j+1)) (G.mat M k) Sp a (at64 W j) (at64 W (j+1))
    (pick a W z) (point a z)

theorem readShort (h : G.shortShare T M W Z a L Sp n = true) (hk : k<n) :
    sectionAt T M W Z a L Sp k := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [G.shortShare,Bool.and_eq_true,Nat.beq_eq,Nat.blt_eq,Nat.ble_eq] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl|e
    · obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨j,l⟩,u⟩,v⟩,w⟩,x⟩,y⟩,z⟩,c⟩,_⟩ := h
      have t : Nat.add (Nat.mul a 100) (at64 Z k) = point a (at64 Z k) := by
        change a*100+_ = _
        rw [mul_comm];rfl
      rw [t] at l v w c
      exact ⟨j,l,u,v,w,x,y,z,c⟩
    · exact ih h.2 e
end
end T31.Words
