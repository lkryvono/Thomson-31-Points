module
public import T31.Timeline
@[expose] public section
noncomputable section
namespace G16.Bridge
open T31 T31.Words T31.Slip T31.Face T31.CaseGeometry T31.Assembly T31.Rims T31.Census
open Production Receipt31 Finset
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 22000
variable {Y : Config} {A : Faceted Y} {p : T31.Label → ℕ}
    {D : Catalog} {xs : Registry} {c : Contract} {d : Scheme}
structure Equipped (D : Catalog) (c : Contract) (d : Scheme) : Prop where
  shape : D c = d.palette
  sound : d.Sound
  price : (table c.s.val.key).p = (c.b.T.c c.b.L).price
  fits : Card.Seating d c.pool c.paths 0 c.pool.size
def Noted (D : Catalog) (xs : Registry) := ∀ c ∈ xs, ∃ d, Equipped D c d

theorem listing (a : Actual A) (turns : Tours) (ok : Funded c)
    (e : Equipped D c d) (book : InBook A c.s.val p) :
    Nonempty (Listing (D c) A c p) := by
  rw [e.shape]
  have fit : d.Fitted A (tint d.h.size A) := by
    refine Card.fitted a e.sound ?_
    intro i
    obtain ⟨w,x,v,m,_,_,s,h⟩ := book i
    obtain ⟨j,l⟩ := ok.cert.matchesWord w m
    obtain ⟨_,_,_,z,f⟩ := Card.seated a turns s h e.fits l
    exact ⟨_,_,_,_,z,f⟩
  refine ⟨d.args A (tint d.h.size A),e.price,?_⟩
  intro i
  obtain ⟨w,x,v,m,b,q,s,h⟩ := book i
  refine ⟨w,m,b,q,?_⟩
  intro j _ hj
  obtain ⟨_,_,_,z,f⟩ := Card.seated a turns s h e.fits hj
  exact ⟨_,_,_,s.wheel,Card.schedule fit _ z f⟩

theorem negative (turns : Tours) (n : Noted D xs) (p : Backed xs)
    (m : Dismiss xs) : Negative D xs := by
  intro Y A a c h k s
  obtain ⟨q,b⟩ := m A a c h k s
  obtain ⟨d,w⟩ := n c h
  exact ⟨q,listing a turns (p c h) w b⟩

theorem positive (turns : Tours) (n : Noted D xs) (p : Backed xs)
    {key : ℕ} {a : T31.Search.Surface.Invoice.Menu}
    (m : Collected xs key a) : Positive D xs key a := by
  intro Y A act k
  obtain ⟨q,h,b⟩ := m A act k
  refine ⟨q,?_,b⟩
  intro l lo hi
  obtain ⟨e,u⟩ := h l lo hi
  refine ⟨e,?_⟩
  rcases u with ⟨c,mem,eq,start,book⟩|u
  · obtain ⟨d,w⟩ := n c mem
    exact Or.inl ⟨c,mem,eq,start,listing act turns (p c mem) w book⟩
  · exact Or.inr u
end G16.Bridge
end
