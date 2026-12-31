module
meta import T31Reader
public import T31.GeoTrace

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 950000
set_option maxRecDepth 8192
namespace T31.Search.Surface
open Hull27 Hull27.Atlas Finset Packed
open scoped Classical
noncomputable section

variable {A : Hull27.Atlas} {t : Tables31} {G : Ground A t} {σ : Chart}
    {a b l r c h i j : ℕ} {v : View} {T : Target} {U V : List ℕ}
    {K : Hull27.Label → Hull27.Label → Prop}

theorem Tips.bound (f : Tips v a b l r c h) : c≤v.n := by
  rcases f.whereC with q|q <;> omega
theorem Tips.addDomain (f : Tips v a b l r c h) (R : Real T v)
    (e : putDart v a b c i j) : i<size v c ∧ j<size v c := by
  have ha := R.dom f.bd.base
  unfold size
  rcases e with e|e|e|e
  · have := R.dom e
    omega
  all_goals omega
theorem Tips.restored (f : Tips v a b l r c h) (m : Painted A v σ) (R : Real T v) (i : ℕ) :
    i<size v c ↔ ∃ j, afterAdj v a b c i j := by
  constructor
  · intro p
    have := f.bound
    unfold size at p
    by_cases q : i<v.n
    · obtain ⟨j,ij|ji⟩ := (m.visible i).mp q
      · exact ⟨j,.inl (.inl ij)⟩
      · exact ⟨j,.inr (.inl ji)⟩
    have : c=i := by omega
    exact ⟨a,.inl (.inr (.inr (.inr ⟨this,rfl⟩)))⟩
  · rintro ⟨j,d|d⟩
    · exact (f.addDomain R d).1
    · exact (f.addDomain R d).2

structure Play (G : Ground A t) (σ : Chart) (v : View) (a b l r c h : ℕ) (U V : List ℕ) : Prop where
  patch : Painted A v σ
  real : Real (G.target σ) v
  tips : Tips v a b l r c h
  e : c=(G.target σ).turn a b
  trace : Trace v a b l r c h U V

def moreInk (v : View) (σ : Chart) (a b c : ℕ) (x y : Hull27.Label) :=
  putDart v a b c (nm σ x) (nm σ y)

namespace Play
variable (f : Play G σ v a b l r c h U V)
include f

theorem tri : A.Tri (pt σ a) (pt σ b) (pt σ c) :=
  turnTri f.real f.tips.bd.base f.e
theorem more : Cov A (moreInk v σ a b c) :=
  coveredAdd f.patch f.real f.tips.bd.base f.e
theorem ha : a<v.n := (f.real.dom f.tips.bd.base).2
theorem hb : b<v.n := (f.real.dom f.tips.bd.base).1
theorem hc : c<31 := f.e.symm ▸ numLt σ (A.turn (pt σ a) (pt σ b))
theorem sizeLe : size v c≤31 := max_le f.real.size f.hc

theorem postHit (e : putDart v a b c i j) : moreInk v σ a b c (pt σ i) (pt σ j) := by
  have ⟨hi,hj⟩ := f.tips.addDomain f.real e
  rw [moreInk,nm_pt _ (lt_of_lt_of_le hi f.sizeLe),nm_pt _ (lt_of_lt_of_le hj f.sizeLe)]
  exact e

theorem afterEdge (e : putDart v a b c i j) : (G.target σ).adj i j := by
  obtain ⟨hi,hj⟩ := f.tips.addDomain f.real e
  exact ⟨lt_of_lt_of_le hi f.sizeLe,lt_of_lt_of_le hj f.sizeLe,f.more.edge _ _ (f.postHit e)⟩

theorem closed (hi : i<size v c) (off : ¬ Remains v a b l r c h i) :
    ∀ j, afterAdj v a b c i j ↔ (G.target σ).adj i j := by
  have i31 := lt_of_lt_of_le hi f.sizeLe
  have rev (x : Hull27.Label) (hit : moreInk v σ a b c (pt σ i) x) :
      moreInk v σ a b c x (pt σ i) := by
    unfold moreInk at hit ⊢
    rw [nm_pt σ i31] at hit ⊢
    exact Classical.byContradiction (fun q => off (f.trace.remains ⟨hit,q⟩).2)
  have incoming : ∃ x, moreInk v σ a b c x (pt σ i) := by
    obtain ⟨j,d|d⟩ := (f.tips.restored f.patch f.real i).mp hi
    · exact ⟨_,rev _ (f.postHit d)⟩
    · exact ⟨_,f.postHit d⟩
  obtain ⟨x,hx⟩ := incoming
  have all := G.sphere.cycle (pt σ i) (fun u => moreInk v σ a b c u (pt σ i))
    (fun u _ q => rev _ (f.more.turn _ _ q)) x (f.more.edge _ _ hx) hx
  intro j
  constructor
  · rintro (d|d)
    · exact f.afterEdge d
    · exact (G.target σ).sym (f.afterEdge d)
  intro e
  have q := all _ (G.sphere.rev e.2.2)
  rw [moreInk,nm_pt _ e.2.1,nm_pt _ i31] at q
  exact .inr q

theorem equal (hi : i<size v c) (off : ¬ Remains v a b l r c h i)
    {k : ℕ} (actual : Card (afterAdj v a b c i) k) : k=(G.target σ).deg i := by
  have full := G.exactTarget σ i (lt_of_lt_of_le hi f.sizeLe)
  have same := f.closed hi off
  exact Nat.le_antisymm (actual.le full (fun j => (same j).mp)) (full.le actual (fun j => (same j).mpr))

theorem corners : Corners (G.target σ) v a b l r c h := by
  have u := f.tips
  have bd := u.bd
  have ea := lt_of_lt_of_le f.ha f.real.size
  have eb := lt_of_lt_of_le f.hb f.real.size
  refine ⟨bd.base,u.ne,f.e,⟨f.hc,u.ca,u.cb⟩,u.triang,u.whereC,
    ⟨ea,f.hc,G.sphere.rev f.tri.c.edge⟩,⟨eb,f.hc,f.tri.b.edge⟩,u.acOld,u.bcOld,?_,?_⟩
  · intro cl
    by_cases other : ∃ k, k≠h ∧ v.hole k a
    · exact .inl other
    have off : ¬Remains v a b l r c h a := by
      unfold Remains
      have := u.ca
      grind
    refine .inr (f.equal (lt_of_lt_of_le f.ha (le_max_left _ _)) off
      ((f.patch.counted a f.ha).transfer (fun j => ?_)))
    have ac := u.acOld.mpr cl
    have base := bd.base
    have ne := u.ne
    have ca := u.ca
    unfold afterAdj putDart View.adj at *
    grind
  · intro cr
    by_cases other : ∃ k, k≠h ∧ v.hole k b
    · exact .inl other
    have off : ¬Remains v a b l r c h b := by
      unfold Remains
      have := u.cb
      grind
    refine .inr (f.equal (lt_of_lt_of_le f.hb (le_max_left _ _)) off
      ((f.patch.counted b f.hb).transfer (fun j => ?_)))
    have bc := u.bcOld.mpr cr
    have base := bd.base
    have ne := u.ne
    have cb := u.cb
    unfold afterAdj putDart View.adj at *
    grind

theorem finished : Finished (G.target σ) v a b l r c h := by
  have sc : Scalar v (G.target σ) a b l r c h := ⟨f.corners,f.real,f.patch.counted⟩
  exact fun _ used off => f.equal used off (sc.made used)

theorem tail : Unfinished v a b l r c h := by
  by_cases q : ∃ j, j<31 ∧ Remains v a b l r c h j
  · exact .inr q
  have rev (x y) (e : moreInk v σ a b c x y) : moreInk v σ a b c y x :=
    Classical.byContradiction (fun z => q ⟨_,numLt σ x,(f.trace.remains ⟨e,z⟩).2⟩)
  have start := f.postHit (show putDart v a b c b a from .inl f.tips.bd.base)
  let u := pt σ 30
  obtain ⟨x,hx⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0<4) (G.sphere.degree u))
  have e := all_covered G.sphere G.conn f.more rev start (mem_nbr.mp hx)
  have z := (f.tips.addDomain f.real e).1
  rw [nm_pt σ (by decide : 30<31)] at z
  exact .inl (Nat.le_antisymm f.sizeLe z)
end Play

end
end T31.Search.Surface
