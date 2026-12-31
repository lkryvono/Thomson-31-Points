module
public import T31.Blend13

@[expose] public section
set_option maxRecDepth 8192
namespace T31.Words
open Speed CAP Lanes
noncomputable section

def compare (J K U P l r den k : ℕ) :=
  let left := Nat.add (Nat.add (Nat.mul l J) (Nat.mul r K)) (Nat.mul den P)
  let right := Nat.add (Nat.mul den U) (Nat.mul (G.ones 2304)
    (Nat.add (Nat.mul (Nat.add l r) G.H) (Nat.mul den k)))
  G.allGE 2304 left right

def guard (l r den k : ℕ) :=
  Nat.blt l (2^36) && Nat.blt r (2^36) && Nat.blt den (2^36) && Nat.blt k (2^47)
variable {l r den k : ℕ}

theorem left_small (h : guard l r den k = true) {x y z : ℕ}
    (a : x<2^47) (b : y<2^47) (c : z<2^47) :
    l*x+r*y+den*z < 2^95 := by
  simp only [guard,Bool.and_eq_true,Nat.blt_eq] at h
  obtain ⟨⟨⟨u,v⟩,w⟩,_⟩ := h
  have := Nat.mul_le_mul u.le a.le
  have := Nat.mul_le_mul v.le b.le
  have := Nat.mul_le_mul w.le c.le
  omega
theorem right_small (h : guard l r den k = true) {x : ℕ} (a : x<2^47) :
    den*x+((l+r)*G.H+den*k) < 2^95 := by
  simp only [guard,Bool.and_eq_true,Nat.blt_eq] at h
  obtain ⟨⟨⟨u,v⟩,w⟩,z⟩ := h
  have := Nat.mul_le_mul w.le a.le
  have := Nat.mul_le_mul w.le z.le
  unfold G.H
  omega

variable {J K U P : ℕ}
theorem compare_sound (j : Small 2304 J) (m : Small 2304 K) (u : Small 2304 U) (p : Small 2304 P)
    (h : guard l r den k = true) (c : compare J K U P l r den k = true) (i : ℕ) (hi : i<2304) :
    (den:ℝ)*(money (G.get U i)-money (G.get P i)+k) ≤
    (l:ℝ)*money (G.get J i) + (r:ℝ)*money (G.get K i) := by
  have f : l*J+r*K+den*P = packSum 96 2304 (fun z => l*G.get J z+r*G.get K z+den*G.get P z) := by
    rw [packSum_add,packSum_add,packSum_mul,packSum_mul,packSum_mul,← rep j.1,← rep m.1,← rep p.1]
  have g : den*U+G.ones 2304*((l+r)*G.H+den*k) =
      packSum 96 2304 (fun z => den*G.get U z+((l+r)*G.H+den*k)) := by
    rw [packSum_add,packSum_mul,← rep u.1,scalar]
  exact blend_encoded (all_le f g (fun z hz => left_small h (j.2 z hz) (m.2 z hz) (p.2 z hz))
    (fun z hz => right_small h (u.2 z hz)) c i hi)

theorem byRow_small {x : ℕ} (h : Small 48 x) : Small 2304 (G.byRow x) := by
  rw [byRow_eq]
  have t : ∀ i<2304, G.get x (i/48) < 2^96 := fun _ _ => slot_lt .. 
  refine ⟨packSum_lt _ _ _ t,?_⟩
  intro i hi
  change slot 96 _ i < _
  rw [slot_packSum _ _ _ t _ hi]
  exact h.2 _ (by omega)
end
end T31.Words
