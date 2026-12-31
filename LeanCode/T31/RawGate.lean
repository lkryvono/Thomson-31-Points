module
public import T31.RawBox
public import T31.Local4

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane.Fix
open Cert T31.Face
noncomputable section

open Set Block CaseGeometry
set_option maxRecDepth 8192
variable {q : B4.Pack} {n i j l h v z m r a b c : ℕ} {hint : ℕ → ℕ} {f : Cert.Face} {x : B4.Extra}
    {Y : Config} {A : Faceted Y}
def guardCost (q : B4.Pack) (n : ℕ) (f : Cert.Face) (x : B4.Extra) :=
  parallelG q.r.d n f.tp f.cp f.ep x.hdr x.g

def chargeGuard (q : B4.Pack) :=
  ∀ i, i<58 → ∀ f x, q.r.faces[i]? = some f → q.pages[i]? = some x → guardCost q i f x = true

def Tiles (q : B4.Pack) (a : ℕ → ℕ) :=
  ∀ i f x, Running q i f x a → q.r.faces[i]? = some f → q.pages[i]? = some x →
    Spikes q i f ∧ ∀ j b c d, j<f.cp.nl → get 72 (head4 x.hdr j) 0 = rect b c d → InDom q b c d →
      Header q (head4 x.hdr j) ∧ VerifiedBox q x.g j b c d

theorem box_jets (hg : Ready31 A) (code : HasCode A q.r.d)
    (wide : confirm q.r.faces q.pages = true) (geo : SpotGeo q.r.t q.pg)
    (sn : Sensor q.r.d q.r.t hint) (g : chargeGuard q) (t : Tiles q hint) : JetReceipts q Y := by
  intro s st _ i hi f x hf hx p j a b c k v r u w
  have K := row_billG (page_width wide hf hx) st p (g i hi f x hf hx) k v
  have ht : topology q.r.d = true := by
    unfold B4.start headOK common at st
    simp only [Bool.and_eq_true] at st
    exact st.1.1.1.1.1.1.1.1.1.1.2
  have hk : knots q.r.d = true := (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp st).1).2
  have dom : InDom q a b c := ⟨_,_,_,r,u,w,xyz_domain hg code ht hi⟩
  have R : Running q i f x hint := ⟨ht,hk,sn,hi,st,p⟩
  obtain ⟨D,T⟩ := t i f x R hf hx
  obtain ⟨H,B⟩ := T j a b c k K.1 dom
  have S := H.row K.1 dom
  exact ⟨K.2.1.trans S.1,_,bill_price hg code ht hk s hi,row_axesG (K.2.2 S.1) S.2 (R.row D B),
    spot_price geo (sn.node ht hk) hi r.2.2 u.2.2 w.2.2⟩

theorem coupled_tests (hg : Ready31 A) (code : HasCode A q.r.d)
    (ok : readOK q = true) (geo : SpotGeo q.r.t q.pg)
    (sn : Sensor q.r.d q.r.t hint) (g : chargeGuard q) (t : Tiles q hint) : FaceTests q Y := by
  obtain ⟨v,p⟩ := Bool.and_eq_true_iff.mp ok
  exact (box_jets hg code (Bool.and_eq_true_iff.mp v).2 geo sn g t).tests hg code (geo_columns p)

theorem coupled_bound (hg : Ready31 A) (code : HasCode A q.r.d) (pt : PairTest A)
    (box : Box Y q.r.d) (g : chargeGuard q) (t : Tiles q hint) (ok : packetOK q hint = true) :
    385.530838064 - ((q.r.d.mu:ℝ)/scale * (q.r.d.T/scale - Ball.Cert.Packed.dist q.r.d.C Y)) < energy Y := by
  obtain ⟨v,p⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨b,k⟩ := Bool.and_eq_true_iff.mp v
  exact energy_of_tests hg code pt (coupled_tests hg code b (Taken.start p).spots k g t) box
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp b).1).1

end
end T31.One.Lane.Fix
