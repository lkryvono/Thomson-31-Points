module
public import T31.PriceId4
public import T31.LocalRows
public import T31.LanePenalty

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane
open Cert Finset
noncomputable section

open Block CaseGeometry
def Seen (q : B4.Pack) (a b c : ℕ) :=
   ∃ x y z, InRange (meshVal q.r.t) x a ∧ InRange (meshVal q.r.t) y b ∧
     InRange (meshVal q.r.t) z c ∧ 0 ≤ slack x y z

def ScalarFacts (q : B4.Pack) :=
  B4.start q = true → ∀ i, i<58 → ∀ (f : Cert.Face) (x : B4.Extra),
    q.r.faces[i]? = some f → q.pages[i]? = some x → B4.part q i f x = true →
    ∀ j a b c, j<f.cp.nl → get 72 (head4 x.hdr j) 0 = rect a b c → Seen q a b c →
      let l := lows q a b c
      let h := highs q a b c
      SupportRow q a b c (head4 x.hdr j) ∧
      BoundsOn (billP q.r.d i) l h q.r.d i j x.g f.cp f.ep ∧
      CornerData q i (rect a b c) (dueCube (billP q.r.d i) l h off) (cubeH l h)

variable {q : B4.Pack} {Y : Config} {A : Faceted Y}
theorem ScalarFacts.jets (hg : Ready31 A) (code : HasCode A q.r.d)
    (wide : confirm q.r.faces q.pages = true) (t : ScalarFacts q) : JetReceipts q Y := by
  intro s st _ i hi f x hf hx p j a b c k v r u w
  have K := row_bill (page_width wide hf hx) st p k v
  have ht : topology q.r.d = true := by
    unfold B4.start headOK common at st
    simp only [Bool.and_eq_true] at st
    exact st.1.1.1.1.1.1.1.1.1.1.2
  have hk : knots q.r.d = true := (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp st).1).2
  obtain ⟨S,B,C⟩ := t st i hi f x hf hx p j a b c k K.1
    ⟨_,_,_,r,u,w,(xyz_support hg code ht hi).1⟩
  exact ⟨K.2.1.trans S.1,_,bill_price hg code ht hk s hi,row_axes (K.2.2 S.1) S.2 B,C⟩

theorem scalar_sound (hg : Ready31 A) (code : HasCode A q.r.d) (pt : PairTest A)
    (box : Box Y q.r.d) (wide : confirm q.r.faces q.pages = true) (sz : sizes q.pg = true)
    (t : ScalarFacts q) (ok : B4.check q = true) :
    385.530838064 - ((q.r.d.mu:ℝ)/scale * (q.r.d.T/scale - Ball.Cert.Packed.dist q.r.d.C Y)) < energy Y :=
  energy_of_tests hg code pt ((t.jets hg code wide).tests hg code (geo_columns sz)) box ok

end
end T31.One.Lane
