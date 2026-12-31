module
public import T31.R6.Jets
public import T31.Certificates.Raw.Raw16

@[expose] public section
namespace T31.Lanes
open Speed Face
noncomputable section

def coordInt (N j k : ℕ) := at64 (pos N j k) 0
def inBounds (N b j : ℕ) :=
  let l := coordInt N j (lowerIndex b j)
  let u := coordInt N j (upperIndex b j)
  Nat.blt l u && Nat.ble 288230381151711744 l && Nat.ble u 288230387151711744

def which (g : Grid) (k z : ℕ) :=
  (Nat.beq z 0 && Nat.ble (g.addr (k+1)) 288230383621711744) ||
  (Nat.beq z 1 && Nat.ble 288230383621711744 (g.addr k) &&
    Nat.ble (g.addr (k+1)) 288230384671711744) ||
  (Nat.beq z 2 && Nat.blt 0 k && Nat.ble 288230384671711744 (g.addr k))

variable {N b j k z : ℕ} {r : ℝ} {g : Grid}
theorem inBounds_ok (h : inBounds N b j = true) :
    coord N j (lowerIndex b j) < coord N j (upperIndex b j) ∧ span N b j ⊆ Set.Icc (0.5:ℝ) 1.1 := by
  simp only [inBounds,Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq] at h
  constructor
  · have a := (show (coordInt N j (lowerIndex b j):ℝ) < coordInt N j (upperIndex b j) by
      exact_mod_cast h.1.1)
    exact div_lt_div_of_pos_right (sub_lt_sub_right a (Speed.C:ℝ)) Fix.pos
  exact Set.Icc_subset_Icc ((by norm_num [Fix.v,Fix.sc,Speed.C] :
    0.5 ≤ Fix.v 288230381151711744).trans (Fix.mono h.1.2)) ((Fix.mono h.2).trans
    (by norm_num [Fix.v,Fix.sc,Speed.C] : Fix.v 288230387151711744 ≤ 1.1))

theorem which_ok (h : which g k z = true) (m : r ∈ g.piece k) : Coeff.applies z r := by
  have a : Fix.v 288230383621711744 = 0.747 := by norm_num [Fix.v,Fix.sc,Speed.C]
  have c : Fix.v 288230384671711744 = Face.C := by norm_num [Fix.v,Fix.sc,Speed.C,Face.C]
  simp only [which,Bool.or_eq_true,Bool.and_eq_true,Nat.beq_eq,Nat.blt_eq,Nat.ble_eq] at h
  rcases h with (⟨hz,t⟩|⟨⟨hz,l⟩,u⟩)|⟨⟨hz,b⟩,d⟩
  · exact Or.inl ⟨hz, m.2.trans ((Fix.mono t).trans a.le)⟩
  · exact Or.inr (Or.inl ⟨hz,a.ge.trans ((Fix.mono l).trans m.1.1),m.2.trans ((Fix.mono u).trans c.le)⟩)
  · exact Or.inr (Or.inr ⟨hz,(c.ge.trans (Fix.mono d)).trans_lt (m.1.2.resolve_left b.ne')⟩)

theorem isEnd.mem (h : inBounds N b j = true) (d : isEnd b j k) :
    coord N j k ∈ span N b j := by
  have a := (inBounds_ok h).1.le
  rcases d with rfl|rfl
  · exact ⟨le_rfl,a⟩
  · exact ⟨a,le_rfl⟩

end
end T31.Lanes
