module
meta import T31Reader
public import T31.GeoMatch

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
namespace T31.Search.Surface
open Hull27 Hull27.Atlas Finset Packed
open scoped Classical
noncomputable section

def skipH (h k : ℕ) := if k<h then k else k+1

structure Slots (v : View) (a b l r c h : ℕ) (U V : List ℕ) (L : ℕ → Prop) (n : ℕ) : Prop where
  old : ∀ k, (∃ j, v.hole k j) ↔ k<n+1
  bound : n<4
  sel : h≤n
  wide : V≠[] → n<3
  exactH : ∀ k j, inserted v a b l r c h L k j ↔
    (k<n ∧ v.hole (skipH h k) j) ∨ (k=n ∧ j∈U) ∨ (k=n+1 ∧ j∈V)

variable {a b l r c h x y i j k n : ℕ} {v : View} {T : Target}
    {U V m : List ℕ} {L : ℕ → Prop}

theorem skipDiff (h k : ℕ) : skipH h k ≠ h := by unfold skipH; split <;> omega
theorem skipInj (h : ℕ) : Function.Injective (skipH h) := by
  intro i j
  unfold skipH
  split_ifs <;> omega

theorem Trace.slots (d : Trace v a b l r c h U V) (f : Tips v a b l r c h)
    (s : Rings v) (R : Real T v) (hc : c<31) (suit : Suitable v a b l r c h L) :
    ∃ n, Slots v a b l r c h U V L n := by
  obtain ⟨m,le,pref⟩ := s.prefixH
  have act := (pref h).mp ⟨_,f.bd.first⟩
  cases m with
  | zero => omega
  | succ n =>
    have hn : n<4 := by omega
    have stay (k j : ℕ) : stayHole v h k j ↔ k<n ∧ v.hole (skipH h k) j := by
      have low (p : v.hole (skipH h k) j) : k<n := by
        have := (pref _).mp ⟨_,p⟩
        unfold skipH at this
        split at this <;> omega
      rw [show (k<n ∧ v.hole (skipH h k) j) ↔ v.hole (skipH h k) j from ⟨And.right,fun e => ⟨low e,e⟩⟩]
      unfold stayHole skipH
      split
      · rfl
      next b =>
        exact ⟨And.right,fun p => ⟨by have := (pref _).mp ⟨_,p⟩; omega,p⟩⟩
    have existsK (k : ℕ) : existsHole v h k ↔ k<n := by
      constructor
      · rintro ⟨j,_,q⟩
        exact ((stay k j).mp q).1
      · intro low
        obtain ⟨j,hit⟩ := (pref (skipH h k)).mpr (by unfold skipH; split <;> omega)
        exact ⟨j,lt_of_lt_of_le (s.low R hit) R.size,(stay _ _).mpr ⟨low,hit⟩⟩
    have vac (k) : vacantSlot v h k ↔ k=n := by
      rw [vacantSlot,existsK,existsK]
      omega
    have wide (q : V≠[]) : n<3 := by
      have sc := Classical.byContradiction (fun e => q (d.single e))
      have no : ¬vacantSlot v h 3 := (suit.split sc).2.2.2.2.2.2.2
      rw [vac] at no
      omega
    refine ⟨n,pref,hn,by omega,wide,?_⟩
    intro k j
    obtain ⟨matchA,matchB⟩ := d.matches f suit
    rw [inserted,stay,matchA,vac,vac,matchB]
    have low (q : v.hole (skipH h k) j) := lt_of_lt_of_le (s.low R q) R.size
    have small (q : j∈U ∨ j∈V) : j<31 := by
      rcases ((d.unionH j).mp q).1 with ⟨hit,_⟩|eq
      · exact lt_of_lt_of_le (s.low R hit) R.size
      · exact eq ▸ hc
    constructor
    · rintro ⟨_,_,p|p|p⟩
      · exact .inl p
      · exact .inr (.inl ⟨p.2,p.1⟩)
      · exact .inr (.inr ⟨by omega,p.2.2⟩)
    · rintro (p|p|p)
      · exact ⟨by omega,low p.2,.inl p⟩
      · exact ⟨by omega,small (.inl p.2),.inr (.inl ⟨p.2,p.1⟩)⟩
      · have := wide (List.ne_nil_of_mem p.2)
        exact ⟨by omega,small (.inr p.2),.inr (.inr ⟨by omega,by omega,p.2⟩)⟩

namespace Slots
variable (p : Slots v a b l r c h U V L n)
include p

theorem lookup (kh : k≠h) (hj : v.hole k j) :
    ∃ z, z<n ∧ skipH h z=k := by
  have e := (p.old k).mp ⟨j,hj⟩
  by_cases q : k<h
  · exact ⟨k,by have := p.sel;omega,if_pos q⟩
  · exact ⟨k-1,by omega,by unfold skipH;split <;> omega⟩

theorem contiguous (d : Trace v a b l r c h U V) :
    ∃ bnd, bnd≤4 ∧ ∀ k, (∃ j, inserted v a b l r c h L k j) ↔ k<bnd := by
  have occ (k : ℕ) : (∃ j, inserted v a b l r c h L k j) ↔
      k<n ∨ k=n ∧ U≠[] ∨ k=n+1 ∧ V≠[] := by
    constructor
    · rintro ⟨j,q⟩
      rcases (p.exactH k j).mp q with q|q|q
      · exact .inl q.1
      · exact .inr (.inl ⟨q.1,List.ne_nil_of_mem q.2⟩)
      · exact .inr (.inr ⟨q.1,List.ne_nil_of_mem q.2⟩)
    · rintro (q|⟨q,r⟩|⟨q,r⟩)
      · obtain ⟨j,hj⟩ := (p.old (skipH h k)).mpr (by unfold skipH; split <;> omega)
        exact ⟨j,(p.exactH _ _).mpr (.inl ⟨q,hj⟩)⟩
      · obtain ⟨j,hj⟩ := List.exists_mem_of_ne_nil _ r
        exact ⟨j,(p.exactH _ _).mpr (.inr (.inl ⟨q,hj⟩))⟩
      · obtain ⟨j,hj⟩ := List.exists_mem_of_ne_nil _ r
        exact ⟨j,(p.exactH _ _).mpr (.inr (.inr ⟨q,hj⟩))⟩
  have hn := p.bound
  by_cases ev : V=[]
  · by_cases eu : U=[]
    · exact ⟨n,by omega,fun k => by rw [occ];simp [eu,ev]⟩
    · exact ⟨n+1,by omega,fun k => by rw [occ];simp [eu,ev];omega⟩
  have hu : U≠[] := by
    obtain ⟨x,y,u,_⟩ := d.split (Classical.byContradiction (fun e => ev (d.single e)))
    simp [u]
  have wide := p.wide ev
  exact ⟨n+2,by omega,fun k => by rw [occ];simp [hu,ev];omega⟩

end Slots
end
end T31.Search.Surface
