module
public import T31.WildTiles

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
namespace T31.Search.Packed.Wild.Settle
open CaseGeometry Face P16 Finset Rims Lanes FP
noncomputable section
open Surface
variable {Y : Config} {A : Faceted Y} {σ : Chart} {T : Target}
  {F : Order} {D : Swap} {m l L : ℕ → ℕ} {n i j c u v a b : ℕ}

def Returns (F : Order) (m : ℕ → ℕ) (D : Swap) (n : ℕ) :=
  ∀ c, c<3 → ∀ j, j<n → nth F m c j=nth F m c (D c j) → D c j=j

def token (F : Order) (L : ℕ → ℕ) (D : Swap) (c j : ℕ) :=
  6*nth F L c j+nth F L c (D c j)

theorem legalToken (faces : OrderedFaces T F n) (ac : Across F n D)
    (trimmed : Returns F m D n) (lab : ∀ i, i<31 → Label (T.deg i) (l i) (m i))
    (hc : c<3) (hj : j<n) :
    Wild.charge F m D j c < 50 ∧ token F (actual T l m) D c j < 36 ∧
    Fits (Wild.charge F m D j c) (token F (actual T l m) D c j) := by
  let L := actual T l m
  have top (k) (hk : k<n) : nth F L c k < 6 ∧ allows (nth F m c k) (nth F L c k) ∧
      nth F m c k ≤ 6 := (bucketSpec lab (boundsOf faces hk c)).2
  obtain ⟨p,q,r⟩ := top j hj
  obtain ⟨s,t,w⟩ := top _ (ac c hc j hj).1
  unfold Wild.charge token
  change encode _ _ < _ ∧ 6*nth F L c j + nth F L c (D c j) < _ ∧ Fits _ (6*nth F L c j + nth F L c (D c j))
  refine ⟨by unfold encode;split <;> omega,by omega,?_⟩
  unfold encode
  split
  next h =>
    rw [trimmed c hc j hj (h.1.trans h.2.symm)]
    unfold Fits allows at *
    split_ifs <;> omega
  next h =>
    unfold Fits allows at *
    split_ifs <;> omega

def tariff (F : Order) (m L : ℕ → ℕ) (D : Swap) (c j : ℕ) :=
  shift (nth F m c j) (nth F m c (D c j)) (nth F L c j) (nth F L c (D c j))
    (index (nth F L ((c+1)%3) j) (nth F L ((c+2)%3) j))

theorem corrToken (faces : OrderedFaces T F n) (ac : Across F n D)
    (trimmed : Returns F m D n) (lab : ∀ i, i<31 → Label (T.deg i) (l i) (m i))
    (hc : c<3) (hj : j<n) :
    corr (Wild.charge F m D j c) (token F (actual T l m) D c j)
      (token F (actual T l m) D ((c+1)%3) j) (token F (actual T l m) D ((c+2)%3) j) =
    tariff F m (actual T l m) D c j := by
  let L := actual T l m
  have top (r k) (hk : k<n) : nth F L r k < 6 ∧ allows (nth F m r k) (nth F L r k) ∧
      nth F m r k ≤ 6 := (bucketSpec lab (boundsOf faces hk r)).2
  have rem (r) (hr : r<3) : nth F L r (D r j)<6 := (top r _ (ac r hr j hj).1).1
  have first (r) (hr : r<3) : token F L D r j/6=nth F L r j := by
    have := rem r hr;unfold token;omega
  have last : token F L D c j%6=nth F L c (D c j) := by
    have := rem c hc;unfold token;omega
  have u := (top c j hj).2.2
  have v := (top c _ (ac c hc j hj).1).2.2
  change corr _ (token F L D c j) (token F L D _ j) (token F L D _ j) = tariff F m L D c j
  unfold Wild.charge corr tariff encode
  split
  next h =>
    rw [trimmed c hc j hj (h.1.trans h.2.symm)]
    simp [shift]
  next h =>
    have w : 7*nth F m c j+nth F m c (D c j)<49 := by omega
    rw [if_neg (by omega),show (7*nth F m c j+nth F m c (D c j))/7=nth F m c j by omega,
      show (7*nth F m c j+nth F m c (D c j))%7=nth F m c (D c j) by omega,
      first c hc,last,first _ (Nat.mod_lt _ (by decide)),first _ (Nat.mod_lt _ (by decide))]

theorem sameIndex (L : ℕ → ℕ) (h : OrderedFaces T F n)
    (a : Across F n D) (hc : c<3) (hj : j<n) :
    index (nth F L ((c+1)%3) j) (nth F L ((c+2)%3) j) =
    index (nth F L ((c+1)%3) (D c j)) (nth F L ((c+2)%3) (D c j)) := by
  obtain ⟨u,_,e⟩ := a c hc j hj
  have eq {x y z w : ℕ} (x1 : x<31) (y1 : y<31) (z1 : z<31) (w1 : w<31)
      (k : min x y+32*max x y=min z w+32*max z w) :
      index (L x) (L y) = index (L z) (L w) := by
    rcases show x=z ∧ y=w ∨ x=w ∧ y=z by omega with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rfl
    · unfold index;rw [min_comm,max_comm]
  exact eq (boundsOf h hj _) (boundsOf h hj _) (boundsOf h u _) (boundsOf h u _) e

theorem refund (m L : ℕ → ℕ) (h : OrderedFaces T F n) (a : Across F n D) (hc : c<3) :
    ∑ j ∈ range n, tariff F m L D c j = 0 := by
  let q := tariff F m L D c
  have eq : ∑ j ∈ range n, q j = ∑ j ∈ range n, -q j := by
    refine sum_nbij' (D c) (D c) ?_ ?_ ?_ ?_ ?_
    · exact fun i hi => mem_range.mpr (a c hc i (mem_range.mp hi)).1
    · exact fun i hi => mem_range.mpr (a c hc i (mem_range.mp hi)).1
    · exact fun i hi => (a c hc i (mem_range.mp hi)).2.1
    · exact fun i hi => (a c hc i (mem_range.mp hi)).2.1
    intro i hi
    have l := mem_range.mp hi
    obtain ⟨u,r,_⟩ := a c hc i l
    dsimp only [q,tariff]
    rw [r,←sameIndex L h a hc l]
    unfold shift
    exact (neg_sub _ _).symm
  rw [sum_neg_distrib] at eq
  change ∑ j ∈ range n, q j = 0
  omega

end
end T31.Search.Packed.Wild.Settle
