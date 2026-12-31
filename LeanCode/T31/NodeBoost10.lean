module
public import T31.NodeWalkProof10
public import T31.NodeCaps10
@[expose] public section
namespace T31.Node
open T31.One Lane Raw10
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
noncomputable section

def Room10 (s : ℕ) := ∃ D : Box10, s = cube D ∧
  ∀ i j k, i<9 → j<9 → k<9 → 66*2^56 ≤ D i j k ∧ D i j k ≤ 238*2^56

def Heights10 (e : ℕ) := ∃ H : Box10, e = cube H ∧
  ∀ i j k, i<9 → j<9 → k<9 → H i j k ≤ 2^41

theorem room10 {P Q : Box10} (u : Under10 P 110) (v : Under10 Q 62) :
    Room10 (cube (delta P Q)) := by
  refine ⟨_,rfl,?_⟩
  intro i j k a b c
  have := u _ _ _ a b c
  have := v _ _ _ a b c
  unfold delta
  omega

theorem room10_long {b : Raw10} (e : b.Enc) (h : b.Capped) :
    Room10 (Node10.slack b.f b.g b.x b.y b.z) := by
  rw [b.slack_ok e h.all.1 h.all.2.1]
  exact room10 h.plus h.minus
theorem room10_short {b : Raw10} (e : b.Enc) (h : b.Capped) :
    Room10 (Node10.slackA b.f b.g b.x b.y b.z) := by
  rw [b.slackA_ok e h.all.2.2.1 h.all.2.2.2]
  apply room10
  · intro i j k a c d
    have := h.plus i j k a c d
    unfold Raw10.plus flat10 XY10 YZ10 XZ10 at this
    unfold plusA flatA10;omega
  intro i j k a c d
  have := h.minus i j k a c d
  unfold Raw10.minus at this
  unfold minusA;omega

def boosted (s e n : ℕ) := s + (n*2^40)*Node10.o729 - n*e
variable {s e n i j k : ℕ}

theorem boosted_paid (st : Room10 s) (et : Heights10 e) (cap : n ≤ 2^20)
    (a : i<9) (b : j<9) (c : k<9)
    (pay : (boosted s e n).testBit (64*(81*i+9*j+k)+63) = true) :
    test9 s (65536*e) n (81*i+9*j+k) = true := by
  obtain ⟨D,Ed,d⟩ := st
  obtain ⟨W,Ew,w⟩ := et
  rw [Ed,Ew] at pay ⊢
  have T : BoxFit D := by
    intro i j k a b c
    have := d _ _ _ a b c;omega
  have E : BoxFit (fun i j k => 65536*W i j k) := by
    intro i j k a b c
    have := w _ _ _ a b c;dsimp;omega
  have N (i j k : ℕ) (u : i<9) (v : j<9) (t : k<9) :
      n*W i j k ≤ D i j k + n*2^40 := by
    have := Nat.mul_le_mul cap (w i j k u v t)
    have := d _ _ _ u v t;omega
  have F : BoxFit (fun i j k => D i j k + n*2^40 - n*W i j k) := by
    intro i j k a b c
    have := d _ _ _ a b c;dsimp;omega
  have l := Nat.ble_eq.mp (zero9_ok pay 0)
  rw [boosted,cube_const,cube_add,cube_scale,cube_sub N] at l
  have U (r i j k : ℕ) : entry9 r (81*i+9*j+k) = entry9 r (idx9 i j k) := rfl
  change 604462909807314587353088 + 0*entry9 0 (81*i+9*j+k) ≤
    (entry9 _ (81*i+9*j+k) <<< 16)+(0 <<< 56) at l
  rw [Nat.shiftLeft_eq,Nat.shiftLeft_eq,U _ i j k,U _ i j k,cube_at F a b c] at l
  unfold test9
  rw [Nat.ble_eq]
  change 604462909807314587353088+n*entry9 (65536*cube W) (idx9 i j k) ≤
    (entry9 (cube D) (idx9 i j k) <<< 16)+(n <<< 56)
  rw [Nat.shiftLeft_eq,Nat.shiftLeft_eq,cube_scale,cube_at E a b c,cube_at T a b c,
    Nat.mul_left_comm n 65536]
  have := N i j k a b c
  omega

theorem boost_guard {d : Cert.Data} {F : Surface} {T : ℝ} {r : Addr} {g a : ℕ}
    (st : Room10 s) (et : Heights10 e) (cap : n ≤ 2^20)
    (h : AtMask g (Paid10 d F T r s))
    (p : AtMask g (CheckHeight d r (65536*e))) (l : included9 a g = true)
    (test : Node10.pass9 a (boosted s e n) = true) : Safe d F T r a := by
  intro i j k hi hj hk b
  have u : bit g i j k := included9_ok l b
  apply paid10 (n:=n) (h i j k hi hj hk u) (.inr (p i j k hi hj hk u))
  intro x y z hx hy hz
  exact boosted_paid st et cap (by omega) (by omega) (by omega)
    (pass9_ok (try_pass10 test) hi hj hk b hx hy hz)

end
end T31.Node
