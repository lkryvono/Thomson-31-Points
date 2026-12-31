module
public import T31.Deny13
public import T31.FaceBridge
@[expose] public section
set_option maxHeartbeats 2400000
namespace G16.Deny
noncomputable section
open T31 T31.One.Lane
def Band.inside (a : Band) (x : ℝ) := a.l≤x ∧ x≤a.h
def F (x y z : ℝ) := 2*C*(x*y+y*z+z*x) - (C*(x*x+y*y+z*z) + x*y*z)
theorem cyclic (x y z : ℝ) : F x y z = F y z x := by unfold F;ring
theorem posPart (a b : ℕ) : (a:ℝ) - b ≤ ((a-b:ℕ):ℝ) := by
  rw [sub_le_iff_le_add]
  exact_mod_cast (show a ≤ a-b+b by omega)
theorem mid {a : Band} (h : good a = true) : a.inside a.x := by
  simp only [good,Bool.and_eq_true,Nat.ble_eq] at h
  exact ⟨by exact_mod_cast h.1,by exact_mod_cast h.2⟩

theorem upper {a b c : Band} (g : good a = true) {x y z : ℝ}
    (i : a.inside x) (j : b.inside y) (k : c.inside z) :
    F x y z ≤ F a.x y z + diff a b c := by
  have r := mid g
  have yn : 0 ≤ y := le_trans (by positivity) j.1
  have zn : 0 ≤ z := le_trans (by positivity) k.1
  have lo : (b.l:ℝ)*c.l ≤ y*z := mul_le_mul j.1 k.1 (by positivity) yn
  have hi : y*z ≤ (b.h:ℝ)*c.h := mul_le_mul j.2 k.2 zn (by positivity)
  have dn : (C:ℝ)*((a.x:ℝ)+a.l) ≤ C*((a.x:ℝ)+x) :=
    mul_le_mul_of_nonneg_left (add_le_add_right i.1 _) (by positivity)
  have up : (C:ℝ)*((a.x:ℝ)+x) ≤ C*((a.x:ℝ)+a.h) :=
    mul_le_mul_of_nonneg_left (add_le_add_right i.2 _) (by positivity)
  rw [← sub_le_iff_le_add']
  let D := 2*(C:ℝ)*(y+z) - (C*((a.x:ℝ)+x)+y*z)
  have eq : F x y z-F a.x y z = (x-a.x)*D := by unfold D F;ring
  rw [eq]
  unfold diff
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul]
  rcases le_total (a.x:ℝ) x with h|h
  · apply le_trans _ (le_add_of_nonneg_right (by positivity))
    have top := posPart (2*C*(b.h+c.h)) (C*(a.x+a.l)+b.l*c.l)
    apply le_trans (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr h))
    · apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact le_trans (sub_le_sub_right i.2 _) (posPart _ _)
    · push_cast at top
      exact le_trans (sub_le_sub (mul_le_mul_of_nonneg_left (add_le_add j.2 k.2) (by positivity))
        (add_le_add dn lo)) top
  · apply le_trans _ (le_add_of_nonneg_left (by positivity))
    rw [show (x-a.x)*D = ((a.x:ℝ)-x)*(-D) by ring]
    have top := posPart (C*(a.x+a.h)+b.h*c.h) (2*C*(b.l+c.l))
    apply le_trans (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr h))
    · apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact le_trans (sub_le_sub_left i.1 _) (posPart _ _)
    · push_cast at top
      unfold D
      rw [neg_sub]
      exact le_trans (sub_le_sub (add_le_add up hi)
        (mul_le_mul_of_nonneg_left (add_le_add j.1 k.1) (by positivity))) top
theorem denied {a b c : Band} (h : test a b c = true) {x y z : ℝ}
    (i : a.inside x) (j : b.inside y) (k : c.inside z) : F x y z < 0 := by
  simp only [test,Bool.and_eq_true,Nat.blt_eq] at h
  obtain ⟨⟨⟨g,f⟩,e⟩,ht⟩ := h
  have t : 2*(C:ℝ)*(a.x*(b.x:ℝ)+b.x*(c.x:ℝ)+c.x*(a.x:ℝ)) +
      diff a b c + diff b c a + diff c a b <
      C*((a.x:ℝ)*a.x+(b.x:ℝ)*b.x+(c.x:ℝ)*c.x)+(a.x:ℝ)*b.x*c.x := by exact_mod_cast ht
  have l := upper g i j k
  have u := upper f j k (mid g)
  have v := upper e k (mid g) (mid f)
  rw [cyclic (a.x:ℝ) y z] at l
  rw [cyclic (b.x:ℝ) z a.x] at u
  rw [cyclic (c.x:ℝ) a.x b.x] at v
  have last : F a.x b.x c.x + diff a b c + diff b c a + diff c a b < 0 := by
    unfold F
    linarith only [t]
  linarith only [l,u,v,last]

def sq (x : ℝ) := 100000000000000000000*x^2
theorem scaled (x y z : ℝ) :
    F (sq x) (sq y) (sq z) = 10^60 * slack x y z := by
  unfold sq F C slack gram Face.Δ
  simp only [Face.Jet.dot]
  norm_num
  ring
end
end G16.Deny
end
