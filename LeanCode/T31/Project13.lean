module
public import T31.Rim13

@[expose] public section
set_option maxRecDepth 8192
namespace T31.Words
open Speed CAP Lanes
noncomputable section

def block (X k : ℕ) := field X 576 k
variable {v : G.Geometry} {U L R O X n k i : ℕ}
def checkProj (v : G.Geometry) (U O L R X k : ℕ) :=
  Small 6 (block X k) ∧
  G.allGE 972 (G.slope U k * v.x + 10000000*((v.f+(L+R))+G.ones 972*(G.bias U k)))
    (10000000*((G.wide6 (block X k) 6*G.ones 162 + G.H2*G.ones 972)+G.replicateRows O 162 6)) = true

theorem readProj (h : G.proj v U O L R X n = true) (hk : k<n) : checkProj v U O L R X k := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [G.proj,Bool.and_eq_true,Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl|e
    · exact ⟨small_of h.1.1,h.1.2⟩
    · exact ih h.2 e

theorem comparison (x F L R o p w b : ℕ)
    (a : 10000000*((p+G.H2)+o) ≤ w*x + 10000000*((F+(L+R))+b)) :
    money p + money o ≤ money F + money L + money R + ((w:ℝ)/10000000*x + money b) := by
  have t : (10000000:ℝ)*((p+G.H2:ℝ)+o) ≤ w*(x:ℝ) + 10000000*(((F:ℝ)+(L+R:ℝ))+b) := by exact_mod_cast a
  rw [show G.H2 = 2*G.H by decide,Nat.cast_mul,Nat.cast_ofNat] at t
  unfold money
  linarith only [t]

theorem proj (h : G.proj v U O L R X n = true)
    (f : Small 972 v.f) (x : Small 972 v.x) (l : Small 972 L) (r : Small 972 R)
    (o : Small 162 O) (g : guarded U n = true) (hk : k<n) (hi : i<972) :
    money (G.get (block X k) (5-i/162)) + money (G.get O (i%162)) ≤
    money (G.get v.f i) + money (G.get L i) + money (G.get R i) + line U k (G.get v.x i) := by
  obtain ⟨u,t⟩ := readProj h hk
  obtain ⟨w,b⟩ := good g hk
  have a : G.slope U k * v.x + 10000000*((v.f+(L+R))+G.ones 972*(G.bias U k)) =
      packSum 96 972 (fun j => G.slope U k * G.get v.x j +
        10000000*((G.get v.f j+(G.get L j+G.get R j))+G.bias U k)) := by
    rw [packSum_add,packSum_mul,packSum_mul,packSum_add,packSum_add,packSum_add,
        ← rep x.1,← rep f.1,← rep l.1,← rep r.1,scalar]
  have z : 10000000*((G.wide6 (block X k) 6*G.ones 162 + G.H2*G.ones 972)+G.replicateRows O 162 6) =
      packSum 96 972 (fun j => 10000000*((G.get (block X k) (5-j/162)+G.H2)+G.get O (j%162))) := by
    rw [packSum_mul,packSum_add,packSum_add,sixRows,scalar',spread_repeat (by decide) o.1]
  apply comparison
  exact all_le a z (fun j hj => by
      have := upper47 w (x.2 j hj)
      have := f.2 j hj; have := l.2 j hj; have := r.2 j hj; omega)
    (fun j hj => by
      have := o.2 (j%162) (by omega)
      have := u.2 (5-j/162) (by omega)
      unfold G.H2;omega) t i hi
end
end T31.Words
