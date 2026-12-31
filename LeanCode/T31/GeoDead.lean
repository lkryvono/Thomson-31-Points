module
meta import T31Reader
public import T31.GeoSite

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
namespace T31.Search.Surface
open Hull27 Hull27.Atlas Finset Packed CaseGeometry
open scoped Classical
noncomputable section

variable {M : Hull27.Atlas} {t : Tables31} {Y : Config} {B : Faceted Y}
  {seed : Hull27.Label} {n i j g : ℕ} {u : ℕ → Hull27.Label} {σ : Chart}
  {G : Ground M t} {v : View} {T : Target}

theorem Numbered.centerDeg (q : Numbered M seed n σ u) (G : Ground M t) :
    (G.target σ).deg 0=n := by
  change (M.nbr (pt σ 0)).card=n
  rw [q.first,q.tour.size]

theorem Numbered.clockwise (q : Numbered M seed n σ u) (G : Ground M t) :
    Star.Cyclic (G.target σ) 0 (fun j => j+1) := by
  have high := (q.bounds G).2
  apply Star.Trail.cyclic _ (by decide) (rotation G σ)
  constructor
  · rw [q.centerDeg G];intro j h;omega
  · intro j k h _
    dsimp;omega
  · intro z hz
    rw [q.centerDeg G]
    constructor
    · rintro ⟨_,_,adj⟩
      rw [q.first] at adj
      have m := mem_nbr.mpr adj
      rw [←q.tour.rim G] at m
      obtain ⟨j,hj,h⟩ := mem_image.mp m
      have r := mem_range.mp hj
      exact ⟨j,r,pt_inj hz (by omega) ((q.labels j r).trans h).symm⟩
    · rintro ⟨j,hj,rfl⟩
      refine ⟨by decide,hz,?_⟩
      rw [q.first,q.labels j hj]
      exact G.sphere.rev (q.tour.face j hj).a.edge
  · rw [q.centerDeg G]
    intro j h
    refine ⟨by omega,by omega,?_⟩
    have e := (q.tour.face j (by omega)).c.edge
    rw [Nat.mod_eq_of_lt h] at e
    rw [q.labels _ (by omega),q.labels _ h]
    exact G.sphere.rev e

def fired (t : Tables31) (n : ℕ) (w : List ℕ) (p : P.Entry) :=
  ∃ l f g fee, l<4 ∧ f≤1 ∧ g≤1 ∧ 10000000<fee ∧
    p (Star.keyCode t l 0 n f g (rootKey w)) fee

theorem digits (s : ℕ → ℕ) (n : ℕ) :
    rootKey (ranks n s)=Star.numeral (fun i => s i-3) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Star.numeral,←ih]
    simp [rootKey,ranks,List.range_succ]

theorem Numbered.notFired {p : P.Entry} (q : Numbered M seed n σ u) (G : Ground M t)
    (prices : P.PriceOK (Star.allows t (G.target σ)) p) :
    ¬ fired t n (degreeWord M n u) p := by
  rintro ⟨l,f,g,fee,hl,hf,hg,over,h⟩
  let k := Star.keyCode t l 0 n f g (rootKey (degreeWord M n u))
  have ok : Star.allows t (G.target σ) l 0 k := by
    refine ⟨fun j => j+1,fun j => (M.nbr (u j)).card-3,f,g,q.clockwise G,hf,hg,?_,?_⟩
    · rw [q.centerDeg G]
      intro j hj
      left
      change (M.nbr (u j)).card-3=(M.nbr (pt σ (j+1))).card-3
      rw [q.labels j hj]
    · unfold k degreeWord
      rw [q.centerDeg G,digits]
  have z := prices l hl [0] (by simp) (by simp) (fun _ => k) (fun _ => fee)
    (by intro j hj;simp at hj;subst j;exact ⟨ok,h⟩)
  simp at z
  omega

end
end T31.Search.Surface
