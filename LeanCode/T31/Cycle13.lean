module
public import T31.Finish13

@[expose] public section
set_option maxRecDepth 8192
namespace T31.Words
open Speed CAP Lanes
noncomputable section

def price (A i j : ℕ) := money (mat A i j)
variable {M slots tape P V b i k N : ℕ}

theorem close_cost {x A : ℕ} (u : Small 48 x) (t : Small 2304 A)
    (hb : b<48) (hi : i<48) (hV : V<2^47)
    (h : marked i (G.finish V (Nat.add (G.spread x) (G.column A b)))) :
    money V ≤ money (G.get x i) + price A i b := by
  have f : Nat.add (G.spread x) (G.column A b) =
      packSum 4608 48 (fun j => G.get x j + mat A j b) := by
    rw [spread,column_eq _ hb,packSum_add];rfl
  have l := finish f (fun j hj => by
    have := u.2 j hj; have := t.2 (48*j+b) (by omega);unfold mat;omega) hV hi h
  have r : (G.H:ℝ) + V ≤ (G.get x i:ℝ) + mat A i b := by exact_mod_cast l
  unfold price money
  linarith

theorem route_cost (hA : Small 2304 (G.mat M k)) (hb : b<48) (hi : i<48) (hV : V<2^47)
    (h : marked i (G.finish V (G.route M P b k))) :
    let A := G.mat M k
    ∀ c<48, ∀ d<48,
    money V ≤ price A b c + price A c d + price A d i + price A i b := by
  simp only [G.route] at h
  split at h
  · rename_i e
    rw [Bool.and_eq_true] at e
    dsimp only
    intro c hc d hd
    obtain ⟨y,g⟩ := step (small_row hA hb) hA e.1 hc hd
    rw [row_get _ _ hc] at g
    obtain ⟨z,l⟩ := step y hA e.2 hd hi
    have a := close_cost z hA hb hi hV h
    unfold price at a ⊢
    linarith only [g,l,a]
  · exact (finish_zero hV hi h).elim

theorem slot8 (h : G.admissible N slots M = true) {j : ℕ} (hj : j<51) :
    field slots 8 j < 8 := by
  simp only [G.admissible,Bool.and_eq_true,Nat.beq_eq] at h
  have a : slots &&& (G.strideOnes 8 51 * 248) = 0 := h.1.1.2
  rw [stride _ _ (by decide),mul_comm,← packSum_const] at a
  have f := congrArg (fun x => slot 8 x j) a
  rw [slot_and,slot_packSum _ _ _ (fun _ _ => by decide) _ hj,slot_eq 8 0] at f
  simp only [Nat.zero_div,Nat.zero_mod] at f
  exact CAP.lt_of_and_hi_eq_zero 8 3 _ (by decide) (slot_lt 8 slots j) f

def Award (M b i V : ℕ) := ∃ k<8, ∀ c<48, ∀ d<48,
  let A := G.mat M k
  money V ≤ price A b c + price A c d + price A d i + price A i b

theorem live (h : G.admissible N slots M = true)
    (ht : ∀ k<8, Small 2304 (G.mat M k)) (hb : b<48) (hi : i<48)
    (hV : V<2^47) {j : ℕ} (hj : j<51) (a : marked i (G.live M slots tape V b j)) :
    Award M b i V := by
  have e := slot8 h hj
  rw [G.live,if_pos (show Nat.blt (field slots 8 j) 17 = true by rw [Nat.blt_eq];omega)] at a
  exact ⟨_,e,route_cost (ht _ e) hb hi hV a⟩

theorem cyclic (h : G.admissible N slots M = true)
    (ht : ∀ k<8, Small 2304 (G.mat M k)) (hb : b<48) (hi : i<48)
    (hV : V<2^47) (a : G.cyclic M slots tape V 48 = true) :
    Award M b i V := by
  suffices ∀ n≤48, b<n → G.cyclic M slots tape V n = true → Award M b i V from this _ le_rfl hb a
  intro n
  induction n with
  | zero => intro;omega
  | succ n ih =>
    intro hn l g
    rw [G.cyclic,Bool.and_eq_true,Nat.beq_eq] at g
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl|e
    · have z := g.1
      have m := all_marks hi
      rw [← z] at m
      split at m
      · rename_i u
        rw [Bool.and_eq_true,Nat.blt_eq] at u
        unfold marked at m
        change Nat.testBit (_ ||| _) _ = true at m
        rw [Nat.testBit_or,Bool.or_eq_true] at m
        exact m.elim (live h ht hb hi hV (by omega : b<51))
          (live h ht hb hi hV (show Nat.add 37 b < 51 by change 37+b<51;omega))
      · exact live h ht hb hi hV (by omega : b<51) m
    · exact ih (by omega) e g.2
end
end T31.Words
