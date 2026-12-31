module
public import T31.Shift
public import T31.HullPhysicalAngles
public import T31.Ball.Charge

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 1500000
namespace T31.One
open Finset CaseGeometry Cert
open scoped RealInnerProductSpace
noncomputable section

def bill (cost : ℕ → ℝ) : ℕ → List Cert.Face → ℝ
  | _, [] => 0
  | i, _::xs => cost i + bill cost (i+1) xs

def PageRule (q : B4.Pack) (cost : ℕ → ℝ) (i : ℕ)
    (a : List Cert.Face) (x : List B4.Extra) :=
  ∀ j f g, a[j]? = some f → x[j]? = some g → B4.part q (i+j) f g = true →
    ((off:ℝ) - f.tp.goal) / scale ≤ cost (i+j)
def FaceRule (q : B4.Pack) (cost : ℕ → ℝ) :=
  PageRule q cost 0 q.r.faces q.pages

theorem chain_lower {q : B4.Pack} {cost : ℕ → ℝ}
    {i : ℕ} {a : List Cert.Face} {x : List B4.Extra} (localOK : PageRule q cost i a x)
    (ok : B4.chain q i a x = true) :
    i+a.length = 58 ∧ ((a.length:ℝ)*off - sumGoals a) / scale ≤ bill cost i a := by
  induction a generalizing x i with
  | nil =>
    cases x with
    | nil =>
      rw [B4.chain] at ok
      simpa [sumGoals,bill] using Nat.eq_of_beq_eq_true ok
    | cons => simp [B4.chain] at ok
  | cons a t ih =>
    cases x with
    | nil => simp [B4.chain] at ok
    | cons x xs =>
      rw [B4.chain,Bool.and_eq_true] at ok
      have rest : PageRule q cost (i+1) t xs := by
        intro j f g hf hg
        rw [show i+1+j=i+(j+1) by omega]
        exact localOK (j+1) f g hf hg
      obtain ⟨len,part⟩ := ih rest ok.2
      constructor
      · rw [List.length_cons]; change (i+1)+t.length=58 at len; omega
      · rw [bill,sumGoals,List.length_cons]
        change (((t.length+1:ℕ):ℝ)*off - ((a.tp.goal+sumGoals t:ℕ):ℝ)) / scale ≤ _
        push_cast
        refine le_trans (le_of_eq ?_) (add_le_add (localOK 0 a x rfl rfl ok.1) part)
        ring

theorem head_lower {q : B4.Pack} {cost : ℕ → ℝ} (ok : B4.check q = true)
    (localOK : FaceRule q cost) :
    (q.r.d.debt:ℝ) / scale < bill cost 0 q.r.faces := by
  rw [B4.check,Bool.and_eq_true] at ok
  obtain ⟨len,g⟩ := chain_lower localOK ok.2
  have n : q.r.faces.length = 58 := by omega
  rw [n] at g
  have a := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok.1).1).1
  have b := (Bool.and_eq_true_iff.mp a).2
  have c : sumGoals q.r.faces + q.r.d.debt < 58 * off := Nat.blt_eq.mp b
  have h : (sumGoals q.r.faces:ℝ) + q.r.d.debt < 58 * (off:ℝ) := by exact_mod_cast c
  apply lt_of_lt_of_le _ g
  apply (div_lt_div_iff_of_pos_right (by unfold scale; positivity)).mpr
  push_cast
  linarith only [h]

abbrev Pair31 := T31.Face.Pair
structure Transfer where
  pair : Pair31
  frame : V ≃ₗᵢ[ℝ] V
  a : V
  b : V
  p : ℝ
  m : ℝ
  c : ℝ

def Transfer.left (t : Transfer) (Y : Config) :=
  half (t.frame (Y t.pair.1)) t.a t.b t.c t.p t.m 1
def Transfer.right (t : Transfer) (Y : Config) :=
  half (t.frame (Y t.pair.2)) t.a t.b t.c t.p t.m (-1)

def Transfer.Support (t : Transfer) (Y : Config) (ψ : Matrix31) :=
  0 ≤ t.p ∧ 0 ≤ t.m ∧ t.c ≤ ψ t.pair.1 t.pair.2 -
    (t.p-t.m)*‖Y t.pair.1-Y t.pair.2‖^2

def spherical {Y : Config} (A : Faceted Y) (i : Label) :=
  ∑ j,∑ k, if j<k ∧ triangle A.mask i j k then
      angle (product Y j k) (product Y i j) (product Y i k) else 0

def tilt (Y : Config) (k l : Pair31 → Label) (w : Pair31 → ℝ) (e : Pair31) :=
  w e * (corner Y e.1 e.2 (k e) + corner Y e.1 e.2 (l e))

theorem pairs_all (f : Matrix31) :
    ∑ e ∈ T31.Face.Pairs, f e.1 e.2 = pairs f := by
  simp only [T31.Face.Pairs,Faceted.pairs,sum_filter,Fintype.sum_prod_type,pairs]
end
end T31.One
