module
meta import T31Reader
public import T31.GeoOrder
public import T31.GeoNumber

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
namespace T31.Search.Surface
open Hull27 Hull27.Atlas Finset Packed
open scoped Classical
noncomputable section

def words : ℕ → List (List ℕ)
  | 0 => [[]]
  | n+1 => [4,5,6,7,8].flatMap (fun x => (words n).map (x :: ·))

def canonical (w : List ℕ) :=
  (List.range w.length).all (fun r =>
    decide (rootKey w  ≤  rootKey (rearrange w r false)) &&
    decide (rootKey w  ≤  rootKey (rearrange w r true)))
def fitWord (t : Tables31) (n : ℕ) (w : List ℕ) :=
  [4,5,6,7,8].all (fun g =>
    decide (((n::w).filter (· == g)).length  ≤  classCount t g))
def rootList (t : Tables31) (n : ℕ) := (words n).filter (fun w => fitWord t n w && canonical w)

theorem wordMem {w : List ℕ} (h : ∀ i∈w, 4 ≤ i ∧ i ≤ 8) : w∈words w.length := by
  induction w with
  | nil => simp [words]
  | cons x w ih =>
    have u := h x (List.mem_cons_self ..)
    rw [List.length_cons,words]
    exact List.mem_flatMap.mpr ⟨x,by simp;omega,List.mem_map.mpr
      ⟨w,ih (fun i e => h _ (List.mem_cons_of_mem _ e)),rfl⟩⟩

theorem canonical_of_least {w : List ℕ} (h : Least w) : canonical w=true := by
  apply List.all_eq_true.mpr
  intro r hr
  have small := List.mem_range.mp hr
  exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true (h _ small false),decide_eq_true (h _ small true)⟩

structure Numbered (A : Hull27.Atlas) (seed : Hull27.Label) (n : ℕ) (σ : Chart)
    (u : ℕ → Hull27.Label) : Prop where
  tour : Tour A seed n u
  first : pt σ 0=seed
  labels : ∀ i, i<n → pt σ (i+1)=u i

variable {A : Hull27.Atlas} {t : Tables31} {G : Ground A t} {σ : Chart}
  {seed : Hull27.Label} {n i j g : ℕ} {u : ℕ → Hull27.Label}

theorem Tour.number (q : Tour A seed n u) (reg : A.Regular) :
    ∃ σ, Numbered A seed n σ u := by
  obtain ⟨σ,e,p⟩ := realizeWheel seed (fun i hi => reg.ne (q.face i hi).a.edge) q.distinct
  exact ⟨σ,q,e,p⟩

theorem Numbered.wordEq (q : Numbered A seed n σ u) (G : Ground A t) :
    (n::degreeWord A n u)=(List.range (n+1)).map (G.target σ).deg := by
  rw [List.range_succ_eq_map,List.map_cons,List.map_map]
  apply congrArg₂ List.cons
  · exact q.tour.size.symm.trans (congrArg (fun x => (A.nbr x).card) q.first.symm)
  · apply List.map_congr_left
    intro j h
    exact congrArg (fun x => (A.nbr x).card) (q.labels j (List.mem_range.mp h)).symm

theorem Numbered.inList (q : Numbered A seed n σ u) (G : Ground A t)
    (h : Least (degreeWord A n u)) : degreeWord A n u∈rootList t n := by
  have high : n ≤ 8 := q.tour.size ▸ G.upper seed
  apply List.mem_filter.mpr
  refine ⟨?_,Bool.and_eq_true_iff.mpr ⟨?_,canonical_of_least h⟩⟩
  · have legal : ∀ j∈degreeWord A n u, 4 ≤ j ∧ j ≤ 8 := by
      intro j hj
      obtain ⟨k,_,rfl⟩ := List.mem_map.mp hj
      exact ⟨G.sphere.degree _,G.upper _⟩
    have e := wordMem legal
    simpa only [degreeWord,ranks,List.length_map,List.length_range] using e
  · apply List.all_eq_true.mpr
    intro g hg
    apply decide_eq_true
    have range : 4 ≤ g ∧ g ≤ 8 := by simp at hg;omega
    rw [q.wordEq G, List.filter_map,List.length_map,←(G.quotas σ).total g range.1 range.2]
    apply List.Nodup.length_le_of_subset (List.nodup_range.filter _)
    intro k hk
    obtain ⟨low,eq⟩ := List.mem_filter.mp hk
    have := List.mem_range.mp low
    exact List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),eq⟩

theorem pickRoot (G : Ground A t) (q : Tour A seed n u) :
    ∃ B v σ, (B=A ∨ B=flip A) ∧ Ground B t ∧ Numbered B seed n σ v ∧
      degreeWord B n v ∈ rootList t n := by
  obtain ⟨B,v,ori,g,d,least⟩ := leastTour G q
  obtain ⟨σ,num⟩ := d.number g.sphere.toRegular
  exact ⟨B,v,σ,ori,g,num,num.inList g least⟩

end
end T31.Search.Surface
