module
public import T31.Fee4
public import T31.Bridge4

@[expose] public section
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace T31.One.Lane
open Cert
noncomputable section

def costW (p : TP) (i : ℕ) := get 360 p.cost i
def charged (p : TP) (i j : ℕ) := raw4 (costW p i) j + 128

theorem pad_at {p : TP} {w : Wire} {test : TP → Bool} (k : paidCost p w test = true) {i : ℕ} (hi : i<w.n) :
    let b := costW p i
    let a := costW (pad4 p w.n) i
    get 80 a 0 = get 80 b 0 ∧ (∀ j, j<4 → raw4 a j = charged p i j) ∧ raw4 a 4 = raw4 b 4 := by
  obtain ⟨_,u,f⟩ := check_pad k
  have sm : Fits 360 w.n (fun l => get 360 p.cost l + inc4) := fun j hj =>
    (flat_expand (get_lt ..) (f j hj)).1
  have eq : costW (pad4 p w.n) i = costW p i + inc4 := by
    change get 360 (p.cost + rep 360 w.n * inc4) i = get 360 p.cost i + inc4
    have ep : p.cost + rep 360 w.n * inc4 = pack 360 w.n (fun l => get 360 p.cost l + inc4) := by
      rw [rep_mul (by decide : 0<360)]
      exact (congrArg (fun z => z + pack 360 w.n (fun _ => inc4)) (pack_get u).symm).trans (pack_add ..)
    rw [ep,get_pack sm _ hi]
  dsimp only
  rw [eq]
  exact (flat_expand (get_lt ..) (f i hi)).2

theorem lowerBits {x y w : ℕ} (h : get 80 x 0 = get 80 y 0) (b : w ≤ 80) :
    atN x w 0 = atN y w 0 := by
  rw [get0,get0] at h
  have u := congrArg (· % 2^w) h
  simp only [Nat.mod_mod_of_dvd _ (pow_dvd_pow _ b)] at u
  rw [fetch,fetch,pow_zero,Nat.div_one,Nat.div_one]
  exact u

structure Adjusted (p : TP) (w : Wire) (i : ℕ) : Prop where
  key : atN (costW p i) 73 0 = get 168 w.t i
  a : charged p i 0 = get 168 w.a i
  b : charged p i 1 = get 168 w.b i
  c : charged p i 2 = get 168 w.c i
  j : charged p i 3 = get 168 w.j i

theorem wire_test {p : TP} {w : Wire} (h : wireOK p w = true) {i : ℕ} (hi : i<w.n) :
    atN (costW p i) 73 0 = get 168 w.t i ∧ raw4 (costW p i) 0 = get 168 w.a i ∧
    raw4 (costW p i) 1 = get 168 w.b i ∧ raw4 (costW p i) 2 = get 168 w.c i ∧
    raw4 (costW p i) 3 = get 168 w.j i := by
  have u := forall_ok h i hi
  simp only [bind_eq,Bool.and_eq_true,Nat.beq_eq] at u
  exact ⟨u.1,u.2.1.1.1,u.2.1.1.2,u.2.1.2,u.2.2⟩

theorem charges_at {p : TP} {w : Wire} {test : TP → Bool} (k : paidCost p w test = true)
    (h : wireOK (pad4 p w.n) w = true) {i : ℕ} (hi : i<w.n) : Adjusted p w i := by
  obtain ⟨s,t,_⟩ := pad_at k hi
  obtain ⟨r,a,b,c,d⟩ := wire_test h hi
  exact ⟨(lowerBits s (by decide : 73 ≤ 80)).symm.trans r,
    (t 0 (by decide)).symm.trans a,(t 1 (by decide)).symm.trans b,
    (t 2 (by decide)).symm.trans c,(t 3 (by decide)).symm.trans d⟩

theorem walk_paid {p : TP} {w : Wire} (h : walk4 p w = true) :
    paidCost p w (fun t => wireOK t w && route4 t w) = true :=
  (Bool.and_eq_true_iff.mp h).2

theorem fees_at {p : TP} {w : Wire} (h : walk4 p w = true) {i : ℕ} (hi : i<w.n) :
    Adjusted p w i := charges_at (walk_paid h) (Bool.and_eq_true_iff.mp (check_pad (walk_paid h)).1).1 hi
end
end T31.One.Lane
