module
meta import T31Reader
public import T31.GeoSelect
public import T31.GeoLaw
public import T31.StarExclusion

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
namespace T31.Search.Surface
open Hull27 Hull27.Atlas Finset Packed CaseGeometry
open scoped Classical
noncomputable section

variable {A : Hull27.Atlas} {t : Tables31} {Y : Config} {B : Faceted Y}
  {seed : Hull27.Label} {n i j g : ℕ} {u : ℕ → Hull27.Label} {σ ρ : Chart}
  {G : Ground A t} {v : View} {T : Target}

def Pinned (G : Ground A t) (seed : Hull27.Label) (n : ℕ) (u : ℕ → Hull27.Label)
    (T : Target) (v : View) : Prop :=
  ∃ σ, T=G.target σ ∧ Numbered A seed n σ u ∧ n<v.n ∧ Painted A v σ ∧ Rings v

theorem unpin (p : Pinned G seed n u T v) : Realizes G seed T v := by
  obtain ⟨σ,rfl,q,hn,h,w⟩ := p
  exact ⟨σ,rfl,q.first,by omega,h,w⟩

theorem Numbered.align (q : Numbered A seed n σ u) (p : Aligned σ ρ j) (vis : n<j) :
    Numbered A seed n ρ u :=
  ⟨q.tour,(p 0 (by omega)).symm.trans q.first,
     fun i hi => (p (i+1) (by omega)).symm.trans (q.labels i hi)⟩

theorem Numbered.pinned (q : Numbered A seed n σ u) (G : Ground A t)
    (first : t.d8=1 → n=8) : Models t (Pinned G seed n u) (fanHeader n (degreeWord A n u)) := by
  let T := G.target σ
  have p := q.initialProper G
  exact ⟨T,initial T t n,⟨σ,rfl,q,Nat.lt_succ_self _,q.paint G T t,
    wheelRings T t (q.bounds G).1⟩,p,q.enc G first,fun j _ _ => capBlank _ _ j⟩

theorem Ground.pinned (G : Ground A t) (seed : Hull27.Label) (n : ℕ) (u : ℕ → Hull27.Label) :
    Packed.Atlas t (Pinned G seed n u) := by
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
    exact ⟨G.target ρ,_,⟨ρ,rfl,first.align p vis,vis,d,w⟩,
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
