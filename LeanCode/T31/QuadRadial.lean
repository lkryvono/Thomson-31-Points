module
public import T31.QuadTree
public import T31.QuadMv
public import T31.TwoCap

@[expose] public section
noncomputable section
namespace T31.Quad
open Two
def Aff.val (i : Aff) (x : ℝ) : ℝ := rd i.a + rd i.b*x
def Params.R (P : Params) (x : ℝ) :=
  (x⁻¹ - serD 0 P.H (1-x^2/2) / scale)/2

theorem affine_bound {P : Params} {a : Box} {t : Aff} (len : P.H.length ≤ 22)
    (ok : radialOK P.H a t = true) {x : ℝ} (pos : 0 < x) (hx : Has a x) : t.val x ≤ P.R x := by
  let X : ℤ := 2^1600
  have rel : Rel X (resAff (pk X) P.H t) (fun x =>
      residO (at' x) scale P.H + ((-8796093022208:ℤ):ℝ) * ev [0,t.a,t.b] x) :=
    (resid_rel X scale P.H).add ((Rel.of X [0,t.a,t.b]).smul (-8796093022208))
  have p := spos
  have u : (a.lo:ℝ) ≤ scale*x := by rw [mul_comm];exact (div_le_iff₀ p).mp hx.1
  have v : (scale:ℝ)*x ≤ a.hi := by rw [mul_comm];exact (le_div_iff₀ p).mp hx.2
  have h := rel.posOn (show X = 2*2^1599 by unfold X; rw [pow_succ,mul_comm]) (by decide : 0 < scale) ok u
    (by simpa only [last] using v)
  rw [residO_at x scale P.H len] at h
  simp only [ev_cons,ev_nil] at h
  push_cast at h
  unfold Aff.val Params.R rd
  generalize serD 0 P.H (1-x^2/2) = T at h ⊢
  field_simp
  linarith only [h]

theorem valid_left {h : List ℤ} {x : Box} {a : Aff} {g t : Axis}
    (ok : valid h x (.split a g t) = true) : valid h x.left g = true ∧ valid h x.right t = true := by
  simp only [valid,Bool.and_eq_true] at ok;exact ⟨ok.1.2,ok.2⟩
theorem valid_head {h : List ℤ} {x : Box} {t : Axis}
    (ok : valid h x t = true) : radialOK h x t.get = true := by
  cases t <;> simp only [valid,Bool.and_eq_true,Axis.get] at *
  · exact ok
  · exact ok.1.1

theorem Has.split {a : Box} {x : ℝ} (h : Has a x) : Has a.left x ∨ Has a.right x := by
  rcases le_total x a.center with p|p
  · exact .inl ⟨h.1,p⟩
  · exact .inr ⟨p,h.2⟩

theorem Has.inOrder {a b : Box} {x y : ℝ} (h : Has a x) (g : Has b y) (le : x ≤ y) :
    ¬ b.hi < a.lo := not_lt.mpr (rd_le.mp (h.1.trans (le.trans g.2)))

end T31.Quad

-- The local theorem audit includes private lemmas.
