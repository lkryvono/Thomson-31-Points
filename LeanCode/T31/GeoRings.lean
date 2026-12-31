module
meta import T31Reader
public import T31.GeoSlot

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
namespace T31.Search.Surface
open Hull27 Hull27.Atlas Finset Packed
open scoped Classical
noncomputable section

variable {a b l r c h x y i j k n : ℕ} {v : View} {T : Target}
    {U V m : List ℕ} {L : ℕ → Prop}

theorem mixedSides (d : Trace v a b l r c h U V) (f : Tips v a b l r c h)
    (s : Rings v) (R : Real T v)
    (kh : k≠h) (xi : v.hole k i) (xj : v.hole k j)
    (yi : i∈U ∨ i∈V) (yj : j∈U ∨ j∈V) : i=j := by
  have old {x} (hx : v.hole k x) (q : x∈U ∨ x∈V) : v.hole h x := by
    rcases ((d.unionH x).mp q).1 with p|rfl
    · exact p.1
    exact (f.whereC.resolve_right (ne_of_lt (s.low R hx))).2
  exact s.separate _ _ _ _ kh xi (old xi yi) xj (old xj yj)

namespace Slots
variable (p : Slots v a b l r c h U V L n) (d : Trace v a b l r c h U V)
    (f : Tips v a b l r c h) (s : Rings v) (R : Real T v) (suit : Suitable v a b l r c h L)
include p

theorem pair {i j k} (a1 : inserted v a b l r c h L k i)
    (b' : inserted v a b l r c h L k j) :
    (k<n ∧ v.hole (skipH h k) i ∧ v.hole (skipH h k) j) ∨
    (k=n ∧ i∈U ∧ j∈U) ∨ (k=n+1 ∧ i∈V ∧ j∈V) := by
  rw [p.exactH] at a1 b'
  grind

include d f s R suit

theorem separate : ∀ k m i j, k≠m →
    inserted v a b l r c h L k i → inserted v a b l r c h L m i →
    inserted v a b l r c h L k j → inserted v a b l r c h L m j → i=j := by
  intro k m i j ne ki mi kj mj
  rcases p.pair ki kj with ⟨_,u,w⟩|⟨ku,u,w⟩|⟨ku,u,w⟩ <;>
    rcases p.pair mi mj with ⟨_,x,y⟩|⟨mu,x,y⟩|⟨mu,x,y⟩
  · exact s.separate _ _ _ _ (fun e => ne (skipInj h e)) u x w y
  · exact mixedSides d f s R (skipDiff _ _) u w (.inl x) (.inl y)
  · exact mixedSides d f s R (skipDiff _ _) u w (.inr x) (.inr y)
  · exact mixedSides d f s R (skipDiff _ _) x y (.inl u) (.inl w)
  · omega
  · exact (d.inter f suit u x).symm.trans (d.inter f suit w y)
  · exact mixedSides d f s R (skipDiff _ _) x y (.inr u) (.inr w)
  · exact (d.inter f suit x u).symm.trans (d.inter f suit y w)
  · omega

theorem rings (t : Tables31) (lab cap : ℕ → ℕ) :
    Rings (addView t v a b l r c h L lab cap) := by
  have cyc : ∀ k, ∃ X : List ℕ, X.Nodup ∧ (∀ j, v.hole k j ↔ j∈X) ∧
      ∀ i j, (i,j)∈ring X ↔ v.hole k i ∧ v.hole k j ∧ rim v i j := s.cycles
  choose S nd mem edge using cyc
  let W (k) := if k<n then S (skipH h k) else if k=n then U else if k=n+1 then V else []
  have old (k) (q : k<n) : W k=S (skipH h k) := if_pos q
  have eU : W n=U := by simp [W]
  have eV : W (n+1)=V := by simp [W]
  have none (k) (q : n+1<k) : W k=[] := by
    unfold W
    split_ifs <;> first | omega | rfl
  have clean (k) : (W k).Nodup := by
    unfold W
    split_ifs
    · exact nd _
    · exact d.clean.1
    · exact d.clean.2
    exact .nil
  have verts (k j) : inserted v a b l r c h L k j ↔ j∈W k := by
    rw [p.exactH]
    rcases (show k<n ∨ k=n ∨ k=n+1 ∨ n+1<k by omega) with q|rfl|rfl|q
    · rw [old k q,mem]
      grind
    · rw [eU]
      simp
    · rw [eV]
      simp
    · rw [none k q]
      simp only [List.not_mem_nil]
      grind
  have each (k i j) (q : (i,j)∈ring (W k)) : front v a b c i j := by
    apply (d.boundary i j).mpr
    rcases (show k<n ∨ k=n ∨ k=n+1 ∨ n+1<k by omega) with e|rfl|rfl|e
    · rw [old k e] at q
      exact .inl ⟨_,skipDiff _ _,(edge _ _ _).mp q⟩
    · exact .inr (.inl (eU ▸ q))
    · exact .inr (.inr (eV ▸ q))
    · rw [none k e] at q
      exact False.elim (List.not_mem_nil q)
  have covers (i j) (q : front v a b c i j) : ∃ k, (i,j)∈ring (W k) := by
    rcases (d.boundary i j).mp q with ⟨z,zh,zi,zj,e⟩|e|e
    · obtain ⟨w,wn,eq⟩ := p.lookup zh zi
      refine ⟨w,?_⟩
      rw [old _ wn,eq,edge]
      exact ⟨zi,zj,e⟩
    · exact ⟨n,by rw [eU]; exact e⟩
    · exact ⟨n+1,by rw [eV]; exact e⟩
  have sep := p.separate d f s R suit
  refine ⟨fun k => ⟨W k,clean k,verts k,?_⟩,?_,sep,p.contiguous d⟩
  · intro i j
    constructor
    · intro e
      exact ⟨(verts k i).mpr (ring_fst_mem e),(verts k j).mpr (ring_snd e),each _ _ _ e⟩
    · rintro ⟨ki,kj,q⟩
      obtain ⟨z,e⟩ := covers _ _ q
      by_cases eq : k=z
      · exact eq.symm ▸ e
      have ij := sep k z i j eq ki ((verts _ _).mpr (ring_fst_mem e)) kj
        ((verts _ _).mpr (ring_snd e))
      subst i; exact False.elim (q.2 q.1)
  · intro i j q
    obtain ⟨k,e⟩ := covers _ _ q
    exact ⟨k,(verts k i).mpr (ring_fst_mem e),(verts k j).mpr (ring_snd e)⟩

end Slots
end
end T31.Search.Surface
