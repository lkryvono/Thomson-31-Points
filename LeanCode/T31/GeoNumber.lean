module
meta import T31Reader
public import T31.GeoChart

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
namespace T31.Search.Surface
open Hull27 Hull27.Atlas Finset Packed
open scoped Classical
noncomputable section

def WheelId (x : Hull27.Label) (u : ℕ → Hull27.Label) (j : ℕ) :=
  if j=0 then x else u (j-1)

theorem realizePart (n : ℕ) (u : ℕ → Hull27.Label)
    (inj : ∀ i j, i<n → j<n → u i=u j → i=j) :
    ∃ σ : Chart, ∀ i, i<n → pt σ i=u i := by
  induction n with
  | zero => exact ⟨Equiv.refl _,fun i q => by omega⟩
  | succ n ih =>
    obtain ⟨σ,p⟩ := ih (fun i j hi hj => inj i j (by omega) (by omega))
    obtain ⟨ρ,q,h⟩ := uncover σ n (u n)
    have old (j) (hj : j<n) : pt ρ j = u j := (q j hj).symm.trans (p _ hj)
    rcases h with seen|next
    · have eq := (old _ seen).symm.trans (pt_nm ρ (u n))
      have := inj _ n (Nat.lt_succ_of_lt seen) (by omega) eq
      omega
    refine ⟨ρ,fun i hi => ?_⟩
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with low|eq
    · exact old _ low
    · exact (congrArg (pt ρ) (eq.trans next.symm)).trans ((pt_nm ρ (u n)).trans (congrArg u eq.symm))

theorem realizeWheel {n : ℕ} {u : ℕ → Hull27.Label} (x : Hull27.Label)
    (different : ∀ i, i<n → u i≠x) (inj : ∀ i j, i<n → j<n → u i=u j → i=j) :
    ∃ σ : Chart, pt σ 0=x ∧ ∀ i, i<n → pt σ (i+1)=u i := by
  have full : ∀ i j, i<n+1 → j<n+1 → WheelId x u i=WheelId x u j → i=j := by
    intro i j hi hj eq
    unfold WheelId at eq
    split_ifs at eq
    · omega
    · exact (different _ (by omega) eq.symm).elim
    · exact (different _ (by omega) eq).elim
    have := inj _ _ (by omega) (by omega) eq
    omega
  obtain ⟨σ,p⟩ := realizePart _ _ full
  exact ⟨σ,p 0 (by omega),fun i hi => by rw [p _ (by omega)];simp [WheelId]⟩
end
end T31.Search.Surface
