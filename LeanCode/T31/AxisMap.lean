module
public import T31.BalGate
@[expose] public section
noncomputable section
namespace G16.Zone
open Pane Toll G16.Speed T31 T31.Face T31.Axes Deny
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 22000

structure Axis where
  ticks : Nat
  cuts : List Nat
namespace Axis
variable (a : Axis)
def tick (i : Nat) := field a.ticks 40 i
def rad (i : Nat) := ((a.tick i:ℝ)/10000000000)
def bin (r : ℝ) := (a.cuts.filter fun v => decide ((v:ℝ) < 1000000*r)).length
def bucket (j : Nat) := (a.cuts.filter fun v => Nat.blt (Nat.mul v 10000) (a.tick (j+1))).length
def level (j : Nat) :=
  bif Nat.ble (a.tick (j+1)) 7470000000 then 0
  else bif Nat.ble (a.tick (j+1)) 8520000000 then 1 else 2
def band (j : Nat) : Piece :=
  ⟨_root_.Speed.C+a.tick j,_root_.Speed.C+a.tick (j+1),a.level j,.one⟩
def active (j : Nat) := Nat.blt (a.tick j) (a.tick (j+1))
def upper (j : Nat) := Nat.blt 8520000000 (a.tick (j+1))
def check (g : Rail) (t : Till) (j : Nat) :=
  let v := a.tick j
  let w := a.tick (j+1)
  let k := a.bucket j
  Nat.ble v w && Nat.beq (g.h j) (Nat.mul v v) && Nat.beq (g.h (j+1)) (Nat.mul w w) &&
  (bif a.active j then
    (Nat.ble w 7470000000 || Nat.ble 7470000000 v) &&
    (Nat.ble w 8520000000 || Nat.ble 8520000000 v) &&
    (Nat.ble 8500000000 v || Nat.blt (j+1) g.short) &&
    a.cuts.all (fun x => Nat.ble (Nat.mul x 10000) v || Nat.ble w (Nat.mul x 10000)) &&
    Nat.blt k t.K && Nat.ble (t.lo k) j && Nat.blt (j+1) (Nat.add (t.lo k) (t.span k))
   else true)

structure Fits (g : Rail) (t : Till) : Prop where
  first : a.tick 0=5190000000
  last : a.tick (g.n-1)=10623000000
  final : g.h g.n=g.h (g.n-1)
  cover : Scope (a.check g t) 0 (g.n-1)
  short : g.short ≤ g.n
  count : t.n=g.n
def tip (j : Nat) (b : Bool) := bif b then j+1 else j
structure Span (g : Rail) (t : Till) (r : ℝ) (j : Nat) : Prop where
  bound : j+1 < g.n
  valid : a.active j=true
  inside : r ∈ Set.Icc (Fix.v (a.band j).l) (Fix.v (a.band j).u)
  regime : Coeff.applies (a.level j) r
  branch : decide (852/1000 < r) = a.upper j
  near : ∀ b, Nearby g (tip j b) r
  bins : a.bin r<t.K
  range : ∀ b, t.Contains (a.bin r) (tip j b)

variable {a} {g : Rail} {t : Till}
theorem Fits.squares (h : a.Fits g t) {j : Nat} (u : j+1<g.n) :
    a.tick j ≤ a.tick (j+1) ∧ g.h j = a.tick j*a.tick j ∧
    g.h (j+1)=a.tick (j+1)*a.tick (j+1) := by
  have v := h.cover j (Nat.zero_le _) (by omega)
  simp only [check,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq] at v
  exact ⟨v.1.1.1,v.1.1.2,v.1.2⟩

theorem Fits.sorted (h : a.Fits g t) : g.Sorted := by
  intro i j e lim
  induction j,e using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    apply le_trans (ih (by omega))
    by_cases v : k+1=g.n
    · rw [v,h.final,←v,Nat.add_sub_cancel]
    obtain ⟨e,x,y⟩ := h.squares (show k+1<g.n by omega)
    rw [x,y]
    exact Nat.mul_le_mul e e

theorem band_point (i : Nat) : Fix.v (_root_.Speed.C+a.tick i) = a.rad i := by
  simp [Fix.v,Fix.sc,rad]
  norm_num

theorem Fits.side (h : a.Fits g t) {j : Nat} (u : j+1<g.n)
    {r : ℝ} (l : a.rad j<r) (v : r≤a.rad (j+1))
    (q : 8500000000 ≤ a.tick j ∨ j+1 < g.short) (b : Bool) :
    Nearby g (tip j b) r := by
  have z : j ≤ tip j b ∧ tip j b ≤ j+1 := by cases b <;> simp [tip]
  have low : (a.tick j:ℝ) ≤ 10000000000*r := by unfold rad at l; linarith
  have hi : 10000000000*r ≤ (a.tick (j+1):ℝ) := by unfold rad at v; linarith
  have nn : 0 ≤ 10000000000*r := le_trans (by positivity) low
  obtain ⟨_,x,y⟩ := h.squares u
  refine ⟨by omega,⟨?_,?_⟩,?_⟩
  · have m := h.sorted (tip j b-1) j (by omega) (by omega)
    rw [x] at m
    have d : ((g.h (tip j b-1)):ℝ) ≤ (a.tick j:ℝ)*a.tick j := by exact_mod_cast m
    apply d.trans
    unfold Deny.sq
    nlinarith only [mul_self_le_mul_self (Nat.cast_nonneg _) low]
  · have m := h.sorted (j+1) (tip j b+1) (by omega) (by omega)
    rw [y] at m
    have d : (a.tick (j+1):ℝ)*a.tick (j+1) ≤ g.h (tip j b+1) := by exact_mod_cast m
    apply le_trans _ d
    unfold Deny.sq
    nlinarith only [mul_self_le_mul_self nn hi]
  · intro s
    rcases q with q|q
    · have hq : (8500000000:ℝ) ≤ a.tick j := by exact_mod_cast q
      linarith
    · omega

theorem filter_match {L : List Nat} {r : ℝ} {i j : Nat}
    (l : (i:ℝ)/10000000000<r) (u : r≤(j:ℝ)/10000000000)
    (p : L.all (fun x => Nat.ble (Nat.mul x 10000) i || Nat.ble j (Nat.mul x 10000))=true) :
    (L.filter fun (x : ℕ) => decide ((x:ℝ)<1000000*r)) =
      (L.filter fun x => Nat.blt (Nat.mul x 10000) j) := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    simp only [List.all_cons,Bool.and_eq_true,Bool.or_eq_true,Nat.ble_eq] at p
    have d : decide ((x:ℝ)<1000000*r) = Nat.blt (Nat.mul x 10000) j := by
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq,Nat.blt_eq]
      change _ ↔ x*10000 < j
      constructor
      · intro w
        have : (x:ℝ)*10000 < j := by linarith
        exact_mod_cast this
      · intro w
        have q : x*10000≤ i ∨ j≤x*10000 := p.1
        have y : (x:ℝ)*10000 ≤ i := by exact_mod_cast (show x*10000≤ i by omega)
        linarith
    simp only [List.filter_cons,d,ih p.2]
end Axis
end G16.Zone
end
