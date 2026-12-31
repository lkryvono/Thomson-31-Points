module
public import T31.Vector16

@[expose] public section
set_option maxRecDepth 8192
namespace T31.Lanes
open Speed CAP
noncomputable section

def every (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | k+1 => every p k && p k

theorem all_true {p : ℕ → Bool} {n : ℕ} (h : every p n = true) : ∀ i<n, p i = true := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    rw [every,Bool.and_eq_true] at h
    intro i hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|e
    · exact h.2
    · exact ih h.1 i e

def roomWord (v : ℕ) :=
  Nat.blt (at64 v 2) (2^59) && Nat.blt (at64 v 3) (2^42) &&
  Nat.blt (at64 v 4) (2^42) && Nat.blt (at64 v 5) (2^42)
def roomBook (f : Bool) (N W : ℕ) :=
  every (fun u => Nat.blt (wt W u) (2^42) && Nat.ble (adj W u) (2^44)) (if f then 6 else 8) &&
    every (fun k => every (fun t =>
      let a := if f then F.transfer (F.node N k) t else trg (F.node N k) t
      Nat.ble (2^44) a && Nat.blt a (2^59)) (if f then 11 else 9)) 9

theorem gross_lt {v a b c e g h : ℕ} (hv : roomWord v = true)
    (pa : a < 2^59) (pb : b < 2^59) (pc : c < 2^59)
    (pe : e < 2^42) (pg : g < 2^42) (ph : h < 2^42) :
    gross v a b c e g h < 2^95 := by
  simp only [roomWord,Bool.and_eq_true,Nat.blt_eq] at hv
  obtain ⟨⟨⟨q,x⟩,y⟩,z⟩ := hv
  have E := Nat.mul_le_mul x.le pe.le
  have G := Nat.mul_le_mul y.le pg.le
  have H := Nat.mul_le_mul z.le ph.le
  unfold gross Speed.S
  omega

theorem need_lt (f : Bool) (x : ℕ) {l : ℕ} (hl : l < 2^59) :
    need f x l < 2^95 := by
  have h := cut_lt x 0 48
  unfold need word Speed.S C
  omega

variable {N W x j k : ℕ} {f : Bool}

theorem room_wt (r : roomBook f N W = true) {u : ℕ} (hu : u < if f then 6 else 8) :
    wt W u < 2^42 ∧ adj W u ≤ 2^44 := by
  rw [roomBook,Bool.and_eq_true] at r
  have t := all_true r.1 u hu
  simpa only [Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq] using t

theorem room_tr (r : roomBook f N W = true) (hj : j<3) (hk : k<3) {t : ℕ}
    (ht : t < if f then 11 else 9) :
    let a := if f then F.transfer (pos N j k) t else trg (pos N j k) t
    2^44 ≤ a ∧ a < 2^59 := by
  rw [roomBook,Bool.and_eq_true] at r
  have e := all_true (all_true r.2 (j*3+k) (by omega)) t ht
  simp only [Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq] at e
  exact e

theorem cash_lt (r : roomBook false N W = true) (hj : j<3) (hk : k<3)
    (h : InRange N W x j) : cash N W x j k < 2^59 := by
  have e := room_tr r hj hk h.2.1
  simp only [Bool.false_eq_true,ite_false] at e
  unfold cash
  exact lt_of_le_of_lt (Nat.sub_le _ _) e.2
theorem extra_lt (r : roomBook true N W = true) (hj : j<3) (hk : k<3)
    (h : InFold x j) : extra N x j k < 2^59 := by
  have q : route x j < 11 := by unfold route; have := h.2; omega
  have e := room_tr r hj hk q
  simp only [ite_true] at e
  exact e.2

theorem room_comb (f : Bool) (R : Bool → Prop) (P Q : Prop) (x y w : ℕ)
    (a : R true → P → x < 2^59 ∧ w < 2^42)
    (b : R false → Q → y < 2^59 ∧ w < 2^42)
    (r : R f) (h : if f then P else Q) : (if f then x else y) < 2^59 ∧ w < 2^42 := by
  cases f
  · exact b r h
  · exact a r h

theorem room_pay (r : roomBook f N W = true) (hj : j<3) (hk : k<3)
    (h : if f then InFold x j else InRange N W x j) :
    pay f N W x j k < 2^59 ∧ wtAt W x j < 2^42 := by
  unfold pay wtAt
  exact room_comb f (fun u => roomBook u N W = true) (InFold x j) (InRange N W x j)
    (extra N x j k) (cash N W x j k) (wt W (upperNib x j))
    (fun p t => ⟨extra_lt p hj hk t,(room_wt p t.1).1⟩)
    (fun p t => ⟨cash_lt p hj hk t,(room_wt p t.1).1⟩) r h

theorem room_value {V n T i : ℕ} (hi : i<27) (r : roomBook f N W = true)
    (p : inputOK f N W T n) (hv : roomWord (pt V i) = true) :
    ∀ a<n, value f N W V i (row T a) < 2^95 := by
  intro a ha
  have g := room_pay r (by decide : 0<3) (show tier i<3 by unfold tier; omega) (p _ (by decide) a ha)
  have h := room_pay r (by decide : 1<3) (show mid i<3 by unfold mid; omega) (p _ (by decide) a ha)
  have l := room_pay r (by decide : 2<3) (show top i<3 by unfold top; omega) (p _ (by decide) a ha)
  exact gross_lt hv g.1 h.1 l.1 g.2 h.2 l.2

end
end T31.Lanes
