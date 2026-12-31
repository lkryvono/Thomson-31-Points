module
import all T31.Certificates.Ball.RData
public import T31.R5.ADone
public import T31.R5.B7Done
public import T31.R5.W6Done
public import T31.R5.Receipt
public import T31.Ball.RCheck

@[expose] public section

namespace T31.Ball.Cert
open Audit
set_option maxHeartbeats 1500000
noncomputable section

theorem families (k : Fin 3) : Family (db k) := by
  fin_cases k
  · exact A.certified
  · exact B7.certified
  · exact W6.certified

variable {d : Thomson31.Parameters} {Y : Config 31}

theorem receipt31 (hd : Thomson31.IsReference d) (r : Receipt (Fin 3))
    (ok : checkReceipt db r = true)
    (hy : Thomson31.IsConfiguration Y) (sy : Thomson31.Stationary Y)
    (le : Thomson31.E Y ≤ Thomson31.E (Thomson31.X d)) (hb : Contains r.bounds Y)
    (lower : (r.margin : ℝ) / 10^11 ≤ Thomson31.E Y - Thomson31.E (Thomson31.X d) -
      (r.ts.map (·.value Y)).sum) : Thomson31.Congruent Y (Thomson31.X d) :=
  receipt_sound hd families r ok hy sy le hb lower

theorem retained (hd : Thomson31.IsReference d) (r : Receipt (Fin 3))
    (mem : r ∈ active ++ zero)
    (hy : Thomson31.IsConfiguration Y) (sy : Thomson31.Stationary Y)
    (le : Thomson31.E Y ≤ Thomson31.E (Thomson31.X d)) (hb : Contains r.bounds Y)
    (lower : (r.margin : ℝ) / 10^11 ≤ Thomson31.E Y - Thomson31.E (Thomson31.X d) -
      (r.ts.map (·.value Y)).sum) : Thomson31.Congruent Y (Thomson31.X d) :=
  receipt31 hd r (List.all_eq_true.mp Audit.ok r mem) hy sy le hb lower

/-- Standalone shifted charge used in a one-hull replay. -/
theorem guarded31 (k : Fin 3) (hd : Thomson31.IsReference d)
    {A : Windows} {l : Labels} {t : ℕ}
    (ok : checkGuard A (db k).W l t (db k).v = true)
    (hy : Thomson31.IsConfiguration Y) (sy : Thomson31.Stationary Y)
    (le : Thomson31.E Y ≤ Thomson31.E (Thomson31.X d)) (hb : Contains A Y)
    (neq : ¬ Thomson31.Congruent Y (Thomson31.X d)) :
    ((t : ℝ)-80)/10^11 < roundedGram l.p Y := by
  obtain ⟨_,c,h⟩ := families k hd
  exact guarded_exterior hd c h ok hy sy le hb neq

theorem active31 {r : Receipt (Fin 3)} (mem : r ∈ active)
    {a : Term (Fin 3)} (ma : a ∈ r.ts) {k : Fin 3} (use : a.useFamily = some k)
    (hd : Thomson31.IsReference d) (hy : Thomson31.IsConfiguration Y) (sy : Thomson31.Stationary Y)
    (le : Thomson31.E Y ≤ Thomson31.E (Thomson31.X d)) (hb : Contains r.bounds Y)
    (neq : ¬ Thomson31.Congruent Y (Thomson31.X d)) :
    ((a.t : ℝ)-80)/10^11 < roundedGram a.labels.p Y := by
  have ok := List.all_eq_true.mp Audit.okA r mem
  simp only [checkReceipt,Bool.and_eq_true,List.all_eq_true] at ok
  have h := ok.1 a ma
  unfold Term.check at h
  rw [use] at h
  exact guarded31 k hd h hy sy le hb neq

end
end T31.Ball.Cert
