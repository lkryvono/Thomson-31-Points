module
meta import T31Reader
public import T31.GeoTopo
public import T31.Exclusion

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
namespace T31.Search.Surface
open Hull27 Hull27.Atlas Finset Packed
open scoped Classical
noncomputable section

abbrev Chart := Equiv.Perm Hull27.Label
def pt (σ : Chart) (i : ℕ) := σ (Fin.ofNat 31 i)
def nm (σ : Chart) (v : Hull27.Label) := (σ.symm v).val
def count (A : Hull27.Atlas) (g : ℕ) := (univ.filter (fun v => (A.nbr v).card=g)).card

structure Ground (A : Hull27.Atlas) (t : Tables31) : Prop where
  sphere : A.Sphere
  pure : A.Pure
  conn : Linked (relation A) (support (relation A))
  upper : ∀ i, (A.nbr i).card≤8
  single : t.d8≤1
  totals : ∀ g, 4≤g → g≤8 → count A g=classCount t g

variable {A : Hull27.Atlas} {t : Tables31} {σ ρ : Chart} {i j k n : ℕ}

theorem pt_def (σ : Chart) (hi : i<31) : pt σ i=σ ⟨i,hi⟩ :=
  congrArg σ (Fin.ext (Nat.mod_eq_of_lt hi))
theorem numLt (σ : Chart) (u : Hull27.Label) : nm σ u < 31 := (σ.symm u).isLt
@[simp] theorem pt_nm (σ : Chart) (u : Hull27.Label) : pt σ (nm σ u)=u := by
  rw [pt_def σ (numLt σ u)]
  exact σ.apply_symm_apply _
theorem nm_pt (σ : Chart) (hi : i<31) : nm σ (pt σ i)=i := by
  rw [pt_def σ hi,nm,σ.symm_apply_apply]
theorem pt_inj (hi : i<31) (hj : j<31) (p : pt σ i=pt σ j) : i=j :=
  (nm_pt σ hi).symm.trans ((congrArg (nm σ) p).trans (nm_pt σ hj))
theorem nm_inj (σ : Chart) : Function.Injective (nm σ) :=
  Function.LeftInverse.injective (pt_nm σ)

def Aligned (σ ρ : Chart) (n : ℕ) := ∀ j, j<n → pt σ j=pt ρ j

theorem uncover (σ : Chart) (n : ℕ) (u : Hull27.Label) :
    ∃ ρ : Chart, Aligned σ ρ n ∧ (nm ρ u<n ∨ nm ρ u=n) := by
  by_cases e : nm σ u<n
  · exact ⟨σ,fun _ _ => rfl,.inl e⟩
  have hn := numLt σ u
  let ρ := σ.trans (Equiv.swap (pt σ n) u)
  have sw (j : ℕ) : pt ρ j=Equiv.swap (pt σ n) u (pt σ j) := rfl
  refine ⟨ρ,fun j hj => ?_,.inr ?_⟩
  · have jn : pt σ j≠pt σ n := fun h =>
      (Nat.ne_of_lt hj) (pt_inj (by omega) (by omega) h)
    have ju : pt σ j≠u := by
      intro q
      have j31 : j<31 := by omega
      rw [←q,nm_pt _ j31] at e
      exact e hj
    rw [sw,Equiv.swap_apply_of_ne_of_ne jn ju]
  · have h : pt ρ n=u := by rw [sw,Equiv.swap_apply_left]
    rw [←h,nm_pt _ (by omega)]

theorem cardNames (σ : Chart) (s : Finset Hull27.Label) :
    Card (fun j => j<31 ∧ pt σ j ∈ s) s.card := by
  refine ⟨s.toList.map (nm σ),s.nodup_toList.map (nm_inj σ),?_,by simp⟩
  intro j
  simp only [List.mem_map,Finset.mem_toList]
  exact ⟨by rintro ⟨u,h,rfl⟩; exact ⟨numLt _ _,by simpa⟩,
    fun h => ⟨pt σ j,h.2,nm_pt _ h.1⟩⟩

namespace Ground
variable (G : Ground A t)

theorem mirror (G : Ground A t) : Ground (flip A) t :=
  ⟨flip_sphere G.sphere G.pure,flip_pure G.sphere.toRegular G.pure,
    G.conn,G.upper,G.single,G.totals⟩

def target (G : Ground A t) (σ : Chart) : Target where
  adj i j := i<31 ∧ j<31 ∧ A.edge (pt σ i) (pt σ j)
  turn i j := nm σ (A.turn (pt σ i) (pt σ j))
  deg i := (A.nbr (pt σ i)).card
  sym h := ⟨h.2.1,h.1,G.sphere.rev h.2.2⟩
  degrees i _ := ⟨G.sphere.degree _,G.upper _⟩
  two := by
    intro a b u v w _ ab ua ub va vb wa wb
    have pair (x : ℕ) (q : A.edge (pt σ a) (pt σ x)) (r : A.edge (pt σ b) (pt σ x)) (hx : x<31) :
        x=nm σ (A.turn (pt σ a) (pt σ b)) ∨ x=nm σ (A.turn (pt σ b) (pt σ a)) := by
      rcases G.sphere.clique _ _ _ ab.2.2 r (G.sphere.rev q) with tri|tri
      · exact .inl (by rw [tri.a.next,nm_pt _ hx])
      · exact .inr (by rw [tri.b.next,nm_pt _ hx])
    have := pair u ua.2.2 ub.2.2 ua.2.1
    have := pair v va.2.2 vb.2.2 va.2.1
    have := pair w wa.2.2 wb.2.2 wa.2.1
    omega

theorem exactTarget (G : Ground A t) (σ : Chart) : ExactTarget (G.target σ) := by
  intro j hj
  apply (cardNames σ (A.nbr (pt σ j))).transfer
  intro k
  simp [target,hj]
theorem irref (G : Ground A t) (σ : Chart) (j : ℕ) (_ : j<31) : ¬(G.target σ).adj j j :=
  fun p => G.sphere.ne p.2.2 rfl
theorem prof (G : Ground A t) : Profile t := by
  refine ⟨?_,G.single⟩
  intro g
  by_cases q : 4≤g ∧ g≤8
  · rw [←G.totals g q.1 q.2]
    exact card_le_univ _
  unfold classCount
  split <;> omega
theorem quotas (G : Ground A t) (σ : Chart) : Quotas (G.target σ) t := by
  refine ⟨G.prof,?_⟩
  intro g lo hi
  rw [←G.totals _ lo hi]
  let P := fun j => j<31 ∧ (G.target σ).deg j=g
  have a : Card P (basket (G.target σ) g).length :=
    ⟨_,List.nodup_range.filter _,fun j => by simp [P],rfl⟩
  have b : Card P (count A g) :=
    (cardNames σ (univ.filter (fun u => (A.nbr u).card=g))).transfer (fun j => by simp [P,target])
  exact Nat.le_antisymm (a.le b (fun _ => id)) (b.le a (fun _ => id))
end Ground
end
end T31.Search.Surface
