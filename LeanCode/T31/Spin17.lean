module
public import T31.Cash

@[expose] public section
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
namespace T31.Slip
open CaseGeometry Face Rims Finset Assembly Census Words Ledger15 CAP
noncomputable section
variable {Y : Config} {A : Faceted Y} {i : T31.Label} {v : ℕ → T31.Label}
theorem roll (g : Ready31 A) (w : Wheel A i v) (r : ℕ) :
    Wheel A i (fun j => v (r+j)) := by
  let d := deg A i
  have pos : 0<d := by have : 4≤d := g.four i; omega
  have inj : Set.InjOn (fun j => v (r+j)) ↑(range d) := by
    intro x hx y hy h
    change v (r+x) = v (r+y) at h
    rw [← w.wrap (r+x),← w.wrap (r+y)] at h
    have e : (r+x)%d = (r+y)%d :=
      w.inj (mem_range.mpr (Nat.mod_lt _ pos)) (mem_range.mpr (Nat.mod_lt _ pos)) h
    have a : x%d = y%d := Nat.ModEq.add_left_cancel' r (n:=d) e
    simpa [Nat.mod_eq_of_lt (mem_range.mp hx),Nat.mod_eq_of_lt (mem_range.mp hy)] using a
  refine ⟨fun j => w.edge _,fun j => ?_,fun j => ?_,fun j => ?_,inj,?_⟩
  · rw [w.next,add_assoc]
  · rw [← add_assoc,w.back]
  · rw [← w.wrap (r+j%deg A i),← w.wrap (r+j),Nat.add_mod_mod]
  · apply eq_of_subset_of_card_le
    · intro a h
      obtain ⟨j,_,rfl⟩ := mem_image.mp h
      exact (A.neighbor_iff ..).mpr (w.edge _)
    · rw [card_image_of_injOn inj,card_range]
      exact le_rfl

def countAt (j x d : ℕ) : ℕ :=
  (if j=d then 1 else 0) + ∑ k ∈ range (d+4), Redis.one j (slot 2 x k)

/-- Every realizable word over degrees 4..7 has one of the checked
selectors. Illegal words can be skipped using a local witness. -/
structure Allowed (key d x : ℕ) : Prop where
  middle : d<4
  length : x<2^(2*(d+4))
  rim : ∀ j<d+4, 0<d+slot 2 x j
  consecutive : ∀ j<d+4, 0<slot 2 x j+slot 2 x ((j+1)%(d+4))
  cap : ∀ a<4, countAt a x d ≤ Ledger15.multiplicity key a

def labelWord (A : Faceted Y) (i : T31.Label) (v : ℕ → T31.Label) :=
  packSum 2 (deg A i) (fun j => color A (v j))

variable (g : Ready31 A) (hi : ∀ i, deg A i ≤ 8) (lo : (eight A).card ≤ 1) (k : index A<1024)
include g hi lo k
omit g hi lo k in
theorem noEight {u j : ℕ} (a : 0 < Ledger15.multiplicity u j)
    (b : j<5) (k : u<1024) : j<4 := by
  by_contra h
  have e : j=4 := by omega
  subst j
  change 0 < u/1024 at a
  omega

theorem small4 (i) : color A i < 4 :=
  noEight (at_i g hi lo i) ((palette_color g hi lo).range i) k

theorem digits (j : ℕ) (u : j<deg A i) :
    slot 2 (labelWord A i v) j = color A (v j) :=
  slot_packSum 2 (deg A i) _ (fun j _ => small4 g hi lo k (v j)) j u

theorem legal (w : Wheel A i v) :
    Allowed (index A) (color A i) (labelWord A i v) := by
  have d : color A i+4 = deg A i := by
    unfold color
    have : 4≤deg A i := g.four i
    omega
  have p := palette_color g hi lo
  refine ⟨small4 g hi lo k _,?_,?_,?_,?_⟩
  · rw [d]
    exact packSum_lt _ _ _ (fun j _ => small4 g hi lo k (v j))
  · rw [d]
    intro j h
    rw [digits g hi lo k j h]
    exact p.adj _ _ (w.edge _)
  · rw [d]
    intro j h
    rw [digits g hi lo k j h,digits g hi lo k _ (Nat.mod_lt _ (by omega)),w.wrap,← w.next]
    exact p.adj _ _ (g.sphere.rev (step g (w.edge j)).c.edge)
  · intro a ha
    rw [counts_eq g hi lo _ (by omega)]
    unfold countAt
    rw [d]
    change _ ≤ ∑ j, Redis.one a (color A j)
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg
      (subset_univ (insert i (A.neighbors i))) (fun _ _ _ => Nat.zero_le _))
    have no : i ∉ A.neighbors i := fun h => g.sphere.ne ((A.neighbor_iff ..).mp h) rfl
    rw [sum_insert no,← w.entire,sum_image w.inj]
    refine add_le_add (le_refl (Redis.one a (color A i))) ?_
    apply sum_le_sum
    intro j m
    rw [digits g hi lo k j (mem_range.mp m)]
end
end T31.Slip

-- The local theorem audit includes private lemmas.
