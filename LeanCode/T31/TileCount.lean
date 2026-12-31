module
public import T31.TileSum

@[expose] public section

/-! Count singleton edges, count double edges, then use a flux bound.
This needs no presupposition about the topology of the subfamily. -/
namespace T31.TileSum
open CaseGeometry Finset
noncomputable section

def singles (F : Tiles) := pairs.filter (fun e => (tips F e).card = 1)
def doubles (F : Tiles) := pairs.filter (fun e => (tips F e).card = 2)
variable {F : Tiles}

theorem singles_le {B : Tri} (h : B.card = 3)
    (hs : ∀ e ∈ singles F, e.1 ∈ B ∧ e.2 ∈ B) : (singles F).card ≤ 3 := by
  obtain ⟨i,j,k,ij,jk,rfl⟩ := sorted h
  have sub : singles F ⊆ {(i,j),(i,k),(j,k)} := by
    rintro ⟨x,y⟩ e
    obtain ⟨a,b⟩ := hs _ e
    exact pair_sub ij jk ((mem_pairs _).mp (mem_filter.mp e).1) a b
  exact (card_le_card sub).trans (by simp [ij.ne,jk.ne])

theorem double_count (h : ∀ t ∈ F, t.card = 3) (le : ∀ e ∈ pairs, (tips F e).card ≤ 2) :
    3*F.card = (singles F).card + 2*(doubles F).card := by
  let f := fun (_ _ _ : Label) => (1 : ℕ)
  have col (t) (ht : t ∈ F) : total F f t = 3 := by
    obtain ⟨i,j,k,ij,jk,rfl⟩ := sorted (h _ ht)
    rw [eval F f ij jk ht];rfl
  have row (e) (he : e ∈ pairs) : (∑ z ∈ tips F e, f e.1 e.2 z) =
      (if (tips F e).card = 1 then 1 else 0) + (if (tips F e).card = 2 then 2 else 0) := by
    have := le e he
    simp only [f,sum_const,smul_eq_mul,mul_one];split <;> split <;> omega
  have eq := collect F f
  rw [sum_congr rfl col,sum_congr rfl row,sum_add_distrib,← sum_filter,← sum_filter] at eq
  simp only [sum_const,smul_eq_mul,mul_one] at eq
  simpa only [singles,doubles,Nat.mul_comm] using eq

theorem few (h : ∀ t ∈ F, t.card = 3) (le : ∀ e ∈ pairs, (tips F e).card ≤ 2)
    (three : (singles F).card ≤ 3) (f : Label → Label → Label → ℝ)
    (low : ∀ x y z, x < y → y < z → ({x,y,z} : Tri) ∈ F →
       0.090 ≤ f x y z + (f x z y + f y z x))
    (high : ∀ e ∈ pairs, (∑ z ∈ tips F e, f e.1 e.2 z) ≤
       if (tips F e).card = 1 then 0.205 else 0) :
    F.card ≤ 5 := by
  have col (t) (ht : t ∈ F) : 0.090 ≤ total F f t := by
    obtain ⟨i,j,k,ij,jk,rfl⟩ := sorted (h _ ht)
    rw [eval F f ij jk ht]
    exact low _ _ _ ij jk ht
  have a := sum_le_sum col
  rw [collect] at a
  have b := a.trans (sum_le_sum high)
  rw [← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at b
  change (F.card : ℝ) * 0.090 ≤ ((singles F).card : ℝ) * 0.205 at b
  have q : 90 * F.card ≤ 205 * (singles F).card := by
    have u : 90 * (F.card : ℝ) ≤ 205 * ((singles F).card : ℝ) := by linarith
    exact_mod_cast u
  have e := double_count h le
  by_contra! big
  have si : (singles F).card = 3 := by omega
  have fi : F.card = 6 := by omega
  rw [si,fi] at e
  omega
end
end T31.TileSum

-- The local theorem audit includes private lemmas.
