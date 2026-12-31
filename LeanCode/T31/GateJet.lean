module
public import T31.SpotPrice
public import T31.FixReceipt

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane
open Cert Finset
noncomputable section

open Block CaseGeometry
def Header (q : B4.Pack) (w : ℕ) :=
   ∃ v, get 136 v 0 = get 136 w 0 ∧ boxOK q.r.d q.r.t.mesh q.r.t.axes v = true

theorem bit136 {x y : ℕ} (u : get 136 x 0 = get 136 y 0) {i : ℕ} (hi : i<136) :
    x.testBit i = y.testBit i := by
  have t := congrArg (fun z => Nat.testBit z i) u
  simpa only [get_bit,decide_eq_true hi,Bool.true_and,mul_zero,zero_add] using t

theorem cut136 {x y : ℕ} (u : get 136 x 0 = get 136 y 0) :
    get 72 x 0 = get 72 y 0 ∧ x.testBit 72 = y.testBit 72 ∧
     at56 (x >>> 80) 0 = at56 (y >>> 80) 0 := by
  refine ⟨?_,bit136 u (by decide),?_⟩
  · apply Nat.eq_of_testBit_eq
    intro i
    rw [get_bit,get_bit]
    by_cases h : i<72
    · rw [bit136 u (show 72*0+i<136 by omega)]
    simp [h]
  change get 56 (x >>> 80) 0 = get 56 (y >>> 80) 0
  apply Nat.eq_of_testBit_eq
  intro i
  rw [get_bit,get_bit,Nat.testBit_shiftRight,Nat.testBit_shiftRight]
  by_cases h : i<56
  · rw [bit136 u (by omega)]
  simp [h]

def InDom (q : B4.Pack) (a b c : ℕ) :=
   ∃ x y z, InRange (meshVal q.r.t) x a ∧ InRange (meshVal q.r.t) y b ∧
     InRange (meshVal q.r.t) z c ∧ T31.Face.P16.Domain x y z

theorem Header.row {q : B4.Pack} {w a b c : ℕ} (h : Header q w) (key : get 72 w 0 = rect a b c)
    (dom : InDom q a b c) : SupportRow q a b c w := by
  obtain ⟨v,u,p⟩ := h
  obtain ⟨x,y,z,r,s,t,d⟩ := dom
  obtain ⟨e,f,g⟩ := cut136 u
  unfold SupportRow
  rw [← f,← g]
  exact Fix.row_of p (e.trans key) r s t d

def BoxData (q : B4.Pack) :=
  B4.start q = true → ∀ i, i<58 → ∀ (f : Cert.Face) (x : B4.Extra),
    q.r.faces[i]? = some f → q.pages[i]? = some x → B4.part q i f x = true →
    ∀ j a b c, j<f.cp.nl → get 72 (head4 x.hdr j) 0 = rect a b c → InDom q a b c →
      Header q (head4 x.hdr j) ∧
      BoundsOn (billP q.r.d i) (lows q a b c) (highs q a b c) q.r.d i j x.g f.cp f.ep

def readOK (q : B4.Pack) := B4.check q && confirm q.r.faces q.pages && sizes q.pg
variable {q : B4.Pack} {Y : Config} {A : Faceted Y}
theorem BoxData.jets (hg : Ready31 A) (code : HasCode A q.r.d)
    (wide : confirm q.r.faces q.pages = true) (geo : SpotGeo q.r.t q.pg) (edges : EdgeFees q)
    (t : BoxData q) : JetReceipts q Y := by
  intro s st _ i hi f x hf hx p j a b c k v r u w
  have K := row_bill (page_width wide hf hx) st p k v
  have ht : topology q.r.d = true := by
    unfold B4.start headOK common at st
    simp only [Bool.and_eq_true] at st
    exact st.1.1.1.1.1.1.1.1.1.1.2
  have hk : knots q.r.d = true := (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp st).1).2
  have dom : InDom q a b c := ⟨_,_,_,r,u,w,xyz_domain hg code ht hi⟩
  obtain ⟨H,B⟩ := t st i hi f x hf hx p j a b c k K.1 dom
  have S := H.row K.1 dom
  exact ⟨K.2.1.trans S.1,_,bill_price hg code ht hk s hi,row_axes (K.2.2 S.1) S.2 B,
    spot_price geo edges hi r.2.2 u.2.2 w.2.2⟩

theorem read_sound (hg : Ready31 A) (code : HasCode A q.r.d) (pt : PairTest A)
    (box : Box Y q.r.d) (geo : SpotGeo q.r.t q.pg) (edges : EdgeFees q)
    (t : BoxData q) (ok : readOK q = true) :
    385.530838064 - ((q.r.d.mu:ℝ)/scale * (q.r.d.T/scale - Ball.Cert.Packed.dist q.r.d.C Y)) < energy Y := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨c,d⟩ := Bool.and_eq_true_iff.mp a
  exact energy_of_tests hg code pt ((t.jets hg code d geo edges).tests hg code (geo_columns b)) box c

end
end T31.One.Lane
