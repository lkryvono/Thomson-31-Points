module
public import T31.LabelLaw
public import T31.Sort16

@[expose] public section

namespace T31.Labels
open Face

theorem packed_normalized (b : ℕ → ℕ) : P16.normalize (packed b) = packed b := by
  funext i j k
  unfold P16.normalize
  have inv : ∀ a c d, a+c+d = i+j+k →
      min (min a c) d = min (min i j) k →
      max (max a c) d = max (max i j) k →
      packed b a c d = packed b i j k := by
    intro a c d m n o
    simp only [packed,rank,m,n,o]
  split_ifs <;> apply inv <;> omega

/-- Only the 64,824 sorted triples need binding to the producer's family.
The producer can prove a higher lower bound for any of the triples. -/
theorem TableOK.of_packed {P : Rates} {p : Price} {T : Functions} {t : P16.Table}
    {b : ℕ → ℕ} (form : P.price = packed b)
    (harmonic : p.Valid) (baseline : (P.base : ℝ) ≤ P16.S * (p.base - 385.530839))
    (bounded : ∀ r ∈ Set.Icc (0.519:ℝ) 1.0623, Fits P.B T r)
    (raw : Search.P.RawOK (P16.valid p P.W T.corner) t)
    (bind : ∀ i j k, i ≤ j → j ≤ k → k < 72 → P.price i j k ≤ t i j k) :
    TableOK P p T := by
  refine ⟨harmonic,baseline,bounded,?_⟩
  have n : P16.normalize P.price = P.price := by rw [form,packed_normalized]
  rw [← n]
  apply P16.raw_sorted
  intro i j k ij jk hk r u v d
  exact le_trans (Int.cast_le.mpr (bind i j k ij jk hk))
    (raw i j k (by omega) (by omega) hk r u v d)
end T31.Labels

-- The local theorem audit includes private lemmas.
