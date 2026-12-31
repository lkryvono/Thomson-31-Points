module
public import T31.Tariff13

@[expose] public section
set_option maxRecDepth 8192
namespace T31.Tariff
open Search Search.Packed Search.Packed.Star CaseGeometry Words Net
noncomputable section

/-- Fill one unknown from the remaining 4/7 flags and the ordinary 5,6.
Eight is never an unknown in the search packets. -/
def choices (z f g : ℕ) :=
  if z=0 then [2,3] ++ (if f=1 then [1] else []) ++ (if g=1 then [4] else []) else [z]

variable {T : Target} {x f g z n : ℕ}
theorem compatible (b : x<31) (h : Compatible T x z f g) : T.deg x-3 ∈ choices z f g := by
  rcases h with e|⟨rfl,e⟩
  · rw [e]
    unfold choices
    split
    · have := T.degrees x b;omega
    · simp
  · rcases e with e|e|⟨e,rfl⟩|⟨e,rfl⟩ <;> simp [choices,e]

/-- Word reading is big-endian in the search key. Expand the low digit first.
The accumulator below p contains only the completed suffix. -/
def visits (f g : ℕ) (accept : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0,_,p,r => accept r
  | n+1,w,p,r => (choices (w%6) f g).all fun j => visits f g accept n (w/6) (p*6) (r+p*j)

theorem arrived {accept : ℕ → Bool} {u a : ℕ → ℕ}
    (b : ∀ i, i<n → u i<31) (h : ∀ i, i<n → Compatible T (u i) (a i) f g)
    {p r : ℕ} (ok : visits f g accept n (numeral a n) p r = true) :
    accept (r+p*numeral (fun i => T.deg (u i)-3) n) = true := by
  induction n generalizing p r with
  | zero => simpa only [visits,numeral,Nat.mul_zero,Nat.add_zero] using ok
  | succ n ih =>
    have ub := b n (by omega)
    have z := h n (by omega)
    have small : a n<6 := by
      have := T.degrees _ ub
      rcases z with t|t
      · omega
      · have := t.1;omega
    have q : numeral a (n+1)/6=numeral a n := by rw [numeral];omega
    have t : numeral a (n+1)%6=a n := by rw [numeral];omega
    rw [visits,t,q,List.all_eq_true] at ok
    have k := ih (fun i hi => b i (by omega)) (fun i hi => h i (by omega)) (ok _ (compatible ub z))
    rw [numeral]
    convert k using 2
    ring

end
end T31.Tariff
