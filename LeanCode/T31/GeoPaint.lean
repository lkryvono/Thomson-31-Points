module
meta import T31Reader
public import T31.GeoFan
public import T31.GeoCanonical

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
namespace T31.Search.Surface
open Hull27 Hull27.Atlas Finset Packed
open scoped Classical
noncomputable section

variable {A : Hull27.Atlas} {t : Tables31} {T : Target}
  {σ : Chart} {seed : Hull27.Label} {n i j g : ℕ} {u : ℕ → Hull27.Label}
  {x y : Hull27.Label}

theorem wheelFaces (lo : 4 ≤ n) :
    wheelDart n i j ↔ ∃ k, WheelV n k ∧ triple k 0 (succV n k) i j := by
  constructor
  · rintro (⟨rfl,jh⟩|⟨ih,rfl⟩|⟨jh,rfl⟩)
    · let k := if j=1 then n else j-1
      have h : WheelV n k ∧ succV n k=j := by
        unfold k succV WheelV at *
        split_ifs <;> omega
      exact ⟨k,h.1,.inr (.inl ⟨rfl,h.2⟩)⟩
    · exact ⟨_,ih,.inl ⟨rfl,rfl⟩⟩
    · exact ⟨_,jh,.inr (.inr ⟨rfl,rfl⟩)⟩
  · rintro ⟨k,kh,⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · exact .inr (.inl ⟨kh,rfl⟩)
    · exact .inl ⟨rfl,kh.succ⟩
    · exact .inr (.inr ⟨kh,rfl⟩)

theorem triplePt {i j k : ℕ} (hi : i<31) (hj : j<31) (hk : k<31) :
    triple i j k (nm σ x) (nm σ y) ↔ triple (pt σ i) (pt σ j) (pt σ k) x y := by
  have eq {j : ℕ} (h : j<31) (x) : (j=nm σ x ↔ pt σ j=x) :=
    ⟨by rintro rfl; exact pt_nm σ x,by rintro rfl; exact (nm_pt σ h).symm⟩
  simp only [triple,eq hi,eq hj,eq hk]

namespace Numbered
variable (q : Numbered A seed n σ u) (G : Ground A t)
include q G

theorem bounds : 4 ≤ n ∧ n ≤ 8 :=
  q.tour.size ▸ And.intro (G.sphere.degree _) (G.upper _)

theorem face (p : WheelV n i) :
    A.Tri (pt σ i) (pt σ 0) (pt σ (succV n i)) := by
  have low : i-1<n := by have := p.1; have := p.2;omega
  have e := q.tour.face _ low
  have hi := p.1
  have ineq := p.2
  have i1 : pt σ i=u (i-1) := by simpa [Nat.sub_add_cancel hi] using q.labels _ low
  have next : succV n i=(i-1+1)%n+1 := by
    rw [Nat.sub_add_cancel hi]
    rw [succV]
    split
    next eq => rw [eq,Nat.mod_self]
    next ne => rw [Nat.mod_eq_of_lt (by omega)]
  rw [i1,q.first,next,q.labels _ (Nat.mod_lt _ (by omega))]
  exact e

theorem ink (T : Target) (t' : Tables31) (x y) :
    Ink (initial T t' n) σ x y ↔
      ∃ k, WheelV n k ∧ triple (pt σ k) (pt σ 0) (pt σ (succV n k)) x y := by
  change wheelDart n (nm σ x) (nm σ y) ↔ _
  rw [wheelFaces (q.bounds G).1]
  apply exists_congr
  intro k
  apply and_congr_right
  intro h
  have high := (q.bounds G).2
  have a := h.2
  have b := h.succ.2
  exact triplePt (by omega) (by decide) (by omega)

theorem rootCov (T : Target) (t' : Tables31) : Cov A (Ink (initial T t' n) σ) := by
  let K := Ink (initial T t' n) σ
  have spine {i} (e : WheelV n i) : K (pt σ i) (pt σ 0) ∧ K (pt σ 0) (pt σ i) := by
    have := (q.bounds G).2
    have := e.2
    have lt : i<31 := by omega
    exact ⟨(inkAt lt (by decide)).mpr (.inr (.inl ⟨e,rfl⟩)),(inkAt (by decide) lt).mpr (.inl ⟨rfl,e⟩)⟩
  constructor
  · intro x y e
    obtain ⟨k,p,z⟩ := (q.ink G T t' x y).mp e
    exact (turnTriple (q.face G p) z).1
  · intro x y e
    obtain ⟨k,p,z⟩ := (q.ink G T t' x y).mp e
    exact (q.ink G T t' _ _).mpr ⟨k,p,(turnTriple (q.face G p) z).2⟩
  · intro f turn across
    have eq {i} (p : WheelV n i) : f (pt σ i) (pt σ 0)=f (pt σ 0) (pt σ (succV n i)) := by
      simpa only [(q.face G p).a.next] using turn _ _ (spine p).1
    have all (i) (p : WheelV n i) : f (pt σ i) (pt σ 0)=f (pt σ 1) (pt σ 0) := by
      have hi := p.1
      have ineq := p.2
      clear p
      induction i,hi using Nat.le_induction with
      | base => rfl
      | succ i hi ih =>
        have w : WheelV n i := ⟨hi,by omega⟩
        have r := eq w
        rw [succV,if_neg (by omega)] at r
        have next : WheelV n (i+1) := ⟨by omega,ineq⟩
        exact (across _ _ (spine next).1 (spine next).2).trans (r.symm.trans (ih (by omega)))
    have anchor (x y) (e : K x y) : f x y=f (pt σ 1) (pt σ 0) := by
      obtain ⟨k,p,z⟩ := (q.ink G T t' _ _).mp e
      have r := (eq p).symm.trans (all k p)
      rcases z with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact all k p
      · exact r
      · have d := turn _ _ (spine p.succ).2
        rw [(q.face G p).b.next] at d
        exact d.symm.trans r
    exact fun x y u w e z => (anchor x y e).trans (anchor u w z).symm

theorem paint (T : Target) (t' : Tables31) : Painted A (initial T t' n) σ := by
  have lo := (q.bounds G).1
  have v : WheelV n 1 := ⟨by decide,by omega⟩
  refine ⟨q.rootCov G T t',⟨pt σ 1,pt σ 0,?_,?_⟩,wheelVisible T t' lo,fun j _ => wheelCard j n⟩
  · exact (inkAt (by decide : 1<31) (by decide : 0<31)).mpr (.inr (.inl ⟨v,rfl⟩))
  · exact (inkAt (by decide : 0<31) (by decide : 1<31)).mpr (.inl ⟨rfl,v⟩)

theorem initialProper : Proper (G.target σ) t (initial (G.target σ) t n) := by
  have m := q.paint G (G.target σ) t
  obtain ⟨lo,hi⟩ := q.bounds G
  have small : n+1 ≤ 31 := by omega
  have trusted : Trusted (G.target σ) (initialLab (G.target σ) n) (n+1) := by
    intro j nz
    rw [initialLab] at nz ⊢
    split at nz
    next h => exact ⟨h,if_pos h⟩
    contradiction
  apply properOf G σ m.visible m.counted small _ trusted _ _ (fun _ j => wheelTwo lo j)
  · intro i j p
    have ⟨a,b⟩ := wheelDom p
    exact m.cov.edge _ _ ((inkAt (lt_of_lt_of_le a small) (lt_of_lt_of_le b small)).mpr p)
  · exact fun _ hj pending => pendingQuota (G.quotas σ) trusted small hj pending
  · intro j hj
    exact le_of_eq (if_pos hj).symm

end Numbered
end
end T31.Search.Surface
