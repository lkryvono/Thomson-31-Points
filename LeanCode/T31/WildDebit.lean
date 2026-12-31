module
public import T31.WildMove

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
  {t : Tables31} {r : Rates} {e : P.Entry} {p : Price} {tr : P16.Tr}

def collect (q : ℕ → ℕ → ℤ) (j : ℕ) := q 0 j + q 1 j + q 2 j

theorem credit (ac : Across F n D) (faces : OrderedFaces T F n)
    (trimmed : Returns F m D n) (lab : ∀ i, i<31 → Label (T.deg i) (l i) (m i))
    (h : (Fold31.scheme p tr).Valid) (pay : Pay t r e)
    (hj : j<n) {fee : ℕ} (due : e (claim F m D j) fee) :
    let L := actual T l m
    Bought (Fold31.scheme p tr) (token F L D 0 j) (token F L D 1 j) (token F L D 2 j)
      (1000*((fee:ℤ)-r.stride-collect (tariff F m L D) j)) := by
  let L := actual T l m
  have a := legalToken faces ac trimmed lab (c:=0) (by decide) hj
  have b := legalToken faces ac trimmed lab (c:=1) (by decide) hj
  have c := legalToken faces ac trimmed lab (c:=2) (by decide) hj
  have y := sortedLine h (pay.line _ _ due) a.1 b.1 c.1 a.2.1 b.2.1 c.2.1 a.2.2 b.2.2 c.2.2
  unfold adjust at y
  have m0 := corrToken faces ac trimmed lab (c:=0) (by decide) hj
  have m1 := corrToken faces ac trimmed lab (c:=1) (by decide) hj
  have m2 := corrToken faces ac trimmed lab (c:=2) (by decide) hj
  norm_num only [Nat.reduceAdd,Nat.reduceMod] at m0 m1 m2
  rw [m0,m1,m2] at y
  exact y

theorem debit (g : Ready31 A) (b : Bounds31 Y)
    (edges : ∀ i j, T.adj i j → A.Edge (pt σ i) (pt σ j))
    (ac : Across F n D) (faces : OrderedFaces T F n)
    (trimmed : Returns F m D n) (lab : ∀ i, i<31 → Label (T.deg i) (l i) (m i))
    (h : (Fold31.scheme p tr).Valid) (pay : Pay t r e)
    (hj : j<n) {fee : ℕ} (due : e (claim F m D j) fee) :
    let f := Fold31.scheme p tr
    let L := actual T l m
    let out := outgoing Y σ f F L D
    ((1000*((fee:ℤ)-r.stride-collect (tariff F m L D) j):ℤ):ℝ) ≤
      room A f (L ∘ nm σ) (parcel σ (F j)) + (out 0 j + out 1 j + out 2 j) := by
  let L := actual T l m
  let H := L ∘ nm σ
  have d := credit ac faces trimmed lab h pay hj due
  have lt (c) (hc : c<3) : nth F L c (D c j)<6 :=
    (bucketSpec lab (boundsOf faces (ac c hc j hj).1 c)).2.1
  have align (c) : nth F L c j = H (pt σ ((F j).get c)) :=
    (congrArg L (nm_pt σ (boundsOf faces hj c))).symm
  dsimp only [token] at d
  change Bought _ (6*nth F L 0 j+_) (6*nth F L 1 j+_) (6*nth F L 2 j+_) _ at d
  rw [align 0,align 1,align 2] at d
  have a := atTile (L:=H) g b (site g edges (faces.1 j hj))
    (lt 0 (by decide)) (lt 1 (by decide)) (lt 2 (by decide)) d
  dsimp only [outgoing]
  change _ ≤ _ + (outgoing Y σ _ F L D 0 j + outgoing Y σ _ F L D 1 j + outgoing Y σ _ F L D 2 j)
  unfold outgoing
  rw [align 0,align 1,align 2]
  exact a

theorem subtotals (g : Ready31 A) (b : Bounds31 Y)
    (edges : ∀ i j, T.adj i j → A.Edge (pt σ i) (pt σ j))
    (ac : Across F n D) (faces : OrderedFaces T F n)
    (trimmed : Returns F m D n) (lab : ∀ i, i<31 → Label (T.deg i) (l i) (m i))
    (h : (Fold31.scheme p tr).Valid) (pay : Pay t r e)
    (fee : ℕ → ℕ) (due : ∀ j, j<n → e (claim F m D j) (fee j)) :
    let f := Fold31.scheme p tr
    let L := actual T l m
    ((1000*((↑(∑ j ∈ range n, fee j):ℤ)-r.stride*n):ℤ):ℝ) ≤
      ∑ s ∈ A.tiles, room A f (L ∘ nm σ) s := by
  let L := actual T l m
  let H := L ∘ nm σ
  let f := Fold31.scheme p tr
  let part := fun j => parcel σ (F j)
  have lh (i) (hi : i<31) : L i<6 := (bucketSpec lab hi).2.1
  have lt (i) : H i < 6 := lh _ (numLt σ i)
  have sub : (range n).image part ⊆ A.tiles := by
    intro s hs
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hs
    exact site g edges (faces.1 j (mem_range.mp hj))
  have suble : (∑ j ∈ range n, room A f H (part j)) ≤ ∑ s ∈ A.tiles, room A f H s := by
    rw [← sum_image (noRepeat (σ:=σ) faces)]
    apply sum_le_sum_of_subset_of_nonneg sub
    exact fun s hs _ => unbilled g b h lt s hs
  have sum := sum_le_sum (s:=range n) (fun j hj => debit g b edges ac faces trimmed lab h pay
    (mem_range.mp hj) (due j (mem_range.mp hj)))
  have out (c : ℕ) := balance (c:=c) Y σ h faces ac lh
  have give (c : ℕ) := refund (c:=c) m L faces ac
  have net : (∑ j ∈ range n, collect (tariff F m L D) j)=0 := by
    unfold collect
    rw [sum_add_distrib,sum_add_distrib,give (c:=0) (by decide),give (c:=1) (by decide),
      give (c:=2) (by decide),add_zero,add_zero]
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,out (c:=0) (by decide),out (c:=1) (by decide),
    out (c:=2) (by decide),add_zero,add_zero,add_zero,← Int.cast_sum,← mul_sum,
    sum_sub_distrib,sum_sub_distrib,net,sub_zero,sum_const,card_range,nsmul_eq_mul,mul_comm (n:ℤ),
    ← Nat.cast_sum] at sum
  exact sum.trans suble

end
end T31.Search.Packed.Wild.Settle
