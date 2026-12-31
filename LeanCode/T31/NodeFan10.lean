module
public import T31.NodeSorted10
@[expose] public section
namespace T31.Node
open T31.One Lane Finset
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {w : ℕ} {f : ℕ → ℕ}
abbrev IJ10 := Fin 9 × Fin 9
def index8 (z : IJ10) := z.1.val + 8*z.2.val

-- The shift by 8 repeats exactly one slot at each interior join.
-- Each input loses one guard bit. At indices 9*i the contribution is unique.
theorem doubled10 {g : IJ10 → ℕ} (a : ∀ i, g i < 2^w) :
    Fits (w+1) 81 (coef g index8) := by
  intro i _
  let u : IJ10 := (⟨i%8,by omega⟩,⟨i/8%9,by omega⟩)
  let v : IJ10 := (⟨8,by decide⟩,⟨(i/8-1)%9,by omega⟩)
  have pick2 (z : IJ10) (e : index8 z = i) : z = u ∨ z = v := by
    unfold index8 at e
    by_cases h : z.1.val < 8
    · exact Or.inl (Prod.ext (Fin.ext (show z.1.val=i%8 by omega))
        (Fin.ext (show z.2.val=i/8%9 by omega)))
    exact Or.inr (Prod.ext (Fin.ext (show z.1.val=8 by omega))
      (Fin.ext (show z.2.val=(i/8-1)%9 by omega)))
  calc
    _ ≤ ∑ z : IJ10, ((if z = u then g u else 0)+(if z = v then g v else 0)) := by
      apply sum_le_sum;intro z _
      by_cases h : index8 z=i
      · rcases pick2 z h with rfl|rfl <;> simp [h]
      simp [h]
    _ = g u+g v := by simp [sum_add_distrib]
    _ < _ := by rw [pow_succ];have := a u;have := a v;omega

theorem fan_slot (a : Fits w 9 f) {i : ℕ} (p : i<9) :
    get (w+1) (pack (w+1) 9 f * rep ((w+1)*8) 9) (9*i) = f i := by
  let g := fun z : IJ10 => f z.1.val*1
  have E : pack (w+1) 9 f = train (w+1) (fun j : Fin 9 => f j.val) (fun j => j.val) := by
    simp only [pack,train,← Fin.sum_univ_eq_sum_range]
  rw [E,rep_eq (by omega),train_stride,train_mul]
  change get (w+1) (train (w+1) g index8) (9*i) = _
  have fit := doubled10 (w:=w) (g:=g) (by intro j;simpa only [g,mul_one] using a _ j.1.2)
  rw [train_rep (n:=81) (by intro z;unfold index8;omega),get_pack fit _ (by omega)]
  let z : IJ10 := (⟨i,p⟩,⟨i,p⟩)
  have fz : g z=f i := by simp [g,z]
  refine Eq.trans (coef_at g (a:=z) ?_ ?_) fz
  · dsimp [index8,z];omega
  intro b h
  dsimp [index8] at h
  exact Prod.ext (Fin.ext (show b.1.val=i by omega)) (Fin.ext (show b.2.val=i by omega))

theorem fan10 (a : Fits w 9 f) :
    pack (w+1) 9 f * rep ((w+1)*8) 9 &&& (rep ((w+1)*9) 9 * (2^(w+1)-1)) =
      pack ((w+1)*9) 9 f := by
  rw [rep_mul (by omega)]
  have l : 2^(w+1)-1 < 2^((w+1)*9) :=
    lt_of_lt_of_le (Nat.sub_lt (by positivity) (by decide)) (Nat.pow_le_pow_right (by decide) (by omega))
  have t : Fits ((w+1)*9) 9 (fun _ => 2^(w+1)-1) := fun _ _ => l
  have b : Tight ((w+1)*9) 9 ((pack (w+1) 9 f * rep ((w+1)*8) 9) &&&
      pack ((w+1)*9) 9 (fun _ => 2^(w+1)-1)) := lt_of_le_of_lt Nat.and_le_right (tight_pack t)
  refine (pack_get b).symm.trans (pack_eq ?_)
  intro i hi
  rw [get_and,get_pack t i hi,low10 (by decide),fan_slot a hi]

end
end T31.Node
