module
public import T31.GateJet

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane
open Cert Finset
noncomputable section

open Block
def over (t : Tables) (a : ℕ) :=
  Nat.blt 85200000000 (at40 (t.mesh (atN a 12 0)) 0)
def outside (t : Tables) (a b c : ℕ) := over t a && over t b && over t c

theorem over_large {t : Tables} {a : ℕ} (u : over t a = true) {x : ℝ} (h : InRange (meshVal t) x a) :
    (0.850:ℝ) < x := by
  apply lt_of_lt_of_le _ h.1
  have v : (85200000000:ℝ) < (at40 (t.mesh (atN a 12 0)) 0:ℝ) := by exact_mod_cast Nat.blt_eq.mp u
  unfold meshVal scale
  norm_num
  linarith

theorem inside_not_out {q : B4.Pack} {a b c : ℕ} (d : InDom q a b c) :
    outside q.r.t a b c = false := by
  obtain ⟨x,y,z,h,k,l,u⟩ := d
  apply Bool.eq_false_iff.mpr
  intro o
  simp only [outside,Bool.and_eq_true] at o
  exact u.2.2.2.1.elim (over_large o.1.1 h).not_ge (fun e =>
    e.elim (over_large o.1.2 k).not_ge (over_large o.2 l).not_ge)

def RowTable (q : B4.Pack) :=
  B4.start q = true → ∀ i, i<58 → ∀ (f : Cert.Face) (x : B4.Extra),
    q.r.faces[i]? = some f → q.pages[i]? = some x → B4.part q i f x = true →
    ∀ j a b c, j<f.cp.nl → get 72 (head4 x.hdr j) 0 = rect a b c →
      Ordered a → Ordered b → Ordered c →
      outside q.r.t a b c = true ∨ (Header q (head4 x.hdr j) ∧ (InDom q a b c →
      BoundsOn (billP q.r.d i) (lows q a b c) (highs q a b c) q.r.d i j x.g f.cp f.ep))

theorem RowTable.ok {q : B4.Pack} (h : RowTable q) : BoxData q := by
  intro p i hi f x hf hx u j a b c l e d
  have z := inside_not_out d
  have e0 := d
  obtain ⟨_,_,_,ax,by',cz,_⟩ := e0
  rcases h p i hi f x hf hx u j a b c l e ax.2.2 by'.2.2 cz.2.2 with v|⟨a,b⟩
  · rw [z] at v;contradiction
  exact ⟨a,b d⟩

end
end T31.One.Lane
