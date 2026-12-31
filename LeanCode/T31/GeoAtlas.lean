module
meta import T31Reader
public import T31.GeoSeal
public import T31.GeoRings

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 950000
set_option maxRecDepth 8192
namespace T31.Search.Surface
open Hull27 Hull27.Atlas Finset Packed
open scoped Classical
noncomputable section

variable {A : Hull27.Atlas} {t : Tables31} {G : Ground A t} {σ : Chart}
    {a b l r c h : ℕ} {v : View} {T : Target} {U V : List ℕ}

def Realizes (G : Ground A t) (seed : Hull27.Label) (T : Target) (v : View) : Prop :=
  ∃ σ, T=G.target σ ∧ pt σ 0=seed ∧ 0<v.n ∧ Painted A v σ ∧ Rings v

theorem perform (m : Painted A v σ) (w : Rings v) (q : Proper (G.target σ) t v)
    (bd : Boundary v a b l r h) (e : c=(G.target σ).turn a b) (low : c≤v.n) :
    ∃ U V, Play G σ v a b l r c h U V := by
  have f := turnRim m q.real w bd e low
  obtain ⟨U,V,d⟩ := f.trace w q.real
  exact ⟨U,V,m,q.real,f,e,d⟩

theorem Ground.atlas (G : Ground A t) (seed : Hull27.Label) :
    Packed.Atlas t (Realizes G seed) := by
  constructor
  · rintro _ v a b l r h ⟨σ,rfl,first,vis,m,w⟩ q bd
    obtain ⟨ρ,p,u⟩ := uncover σ v.n (A.turn (pt σ a) (pt σ b))
    have R := alignProper m p q
    have d := m.align p q.real
    have e : (G.target ρ).turn a b≤v.n := by
      change nm ρ (A.turn (pt ρ a) (pt ρ b))≤v.n
      rw [←p a (q.real.dom bd.base).2,←p b (q.real.dom bd.base).1]
      omega
    obtain ⟨U,V,play⟩ := perform d w R bd rfl e
    exact ⟨G.target ρ,_,⟨ρ,rfl,(p 0 vis).symm.trans first,vis,d,w⟩,
      R,G.exactTarget ρ,play.corners,play.finished,play.tail⟩
  · rintro _ v a b l r c h L lab cap ⟨σ,rfl,first,vis,m,w⟩ q bd co suit _
    have low := co.whereC.elim (fun h => le_of_lt h.1) le_of_eq
    obtain ⟨U,V,play⟩ := perform m w q bd co.third low
    have f := play.tips
    have d := play.trace
    obtain ⟨n,slots⟩ := d.slots f w q.real co.corner.1 suit
    have sc : Scalar v (G.target σ) a b l r c h := ⟨co,q.real,m.counted⟩
    refine ⟨σ,rfl,first,lt_of_lt_of_le vis (le_max_left _ _),
      ⟨play.more,?_,f.restored m q.real,fun _ hj => sc.made hj⟩,
      slots.rings d f w q.real suit t lab cap⟩
    obtain ⟨x,y,u,z⟩ := m.joined
    exact ⟨x,y,.inl u,.inl z⟩

end
end T31.Search.Surface
