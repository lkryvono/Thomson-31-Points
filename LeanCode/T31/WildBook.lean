module
public import T31.WildDebit

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
namespace T31.Search.Packed.Wild.Settle
open CaseGeometry Face P16 Finset Rims Lanes FP
noncomputable section
open Surface Assembly
variable {Y : Config} {A : Faceted Y} {σ : Chart} {T : Target}
  {F : Order} {D : Swap} {m l : ℕ → ℕ} {n i j c u v a b : ℕ}
  {t : Tables31} {r : Rates} {e : P.Entry} {p : Price} {tr : P16.Tr} {M : Hull27.Atlas}

theorem billSum (bill : List (ℕ × ℕ)) :
    (bill.map Prod.snd).sum = ∑ j ∈ range bill.length, (bill.getD j (0,0)).2 := by
  induction bill with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,ih,List.length_cons,sum_range_succ',add_comm]
    simp

theorem readBill (bill : List (ℕ × ℕ)) (fn : ℕ → ℕ)
    (keys : bill.map Prod.fst=(List.range n).map fn) (lines : ∀ b∈bill, e b.1 b.2) :
    bill.length=n ∧ ∃ fee : ℕ → ℕ, (bill.map Prod.snd).sum=∑ j ∈ range n, fee j ∧
      ∀ j, j<n → e (fn j) (fee j) := by
  have hn := congrArg List.length keys
  simp only [List.length_map,List.length_range] at hn
  refine ⟨hn,fun j => (bill.getD j (0,0)).2,by rw [billSum,hn],?_⟩
  intro j hj
  have u : j<bill.length := by omega
  have k := congrArg (fun w : List ℕ => w[j]?) keys
  simp only [List.getElem?_map,List.getElem?_eq_getElem u,
    List.getElem?_eq_getElem (show j<(List.range n).length by simpa),List.getElem_range,
    Option.map_some,Option.some.injEq] at k
  have ok := lines bill[j] (List.getElem_mem u)
  rw [k] at ok
  simpa only [List.getD,List.getElem?_eq_getElem u,Option.getD_some] using ok

theorem earned (σ : Chart) (L : ℕ → ℕ)
    (deg : ∀ i, T.deg i=(A.neighbors (pt σ i)).card) :
    (∑ j ∈ range 31, income Fold31.sample (T.deg j) (L j)) =
      ∑ i, income (Fold31.scheme p tr) (A.neighbors i).card ((L ∘ nm σ) i) := by
  refine sum_nbij' (pt σ) (nm σ) (fun _ _ => mem_univ _) (fun i _ => mem_range.mpr (numLt σ i))
    (fun _ hj => nm_pt σ (mem_range.mp hj)) (fun _ _ => pt_nm σ _) ?_
  intro j hj
  rw [deg,Function.comp_apply,nm_pt σ (mem_range.mp hj)]
  rfl

theorem settle (act : Actual A) (fold : ∃ p t, (Fold31.scheme p t).Valid)
    (pay : Pay t r e)
    (edges : ∀ i j, T.adj i j → A.Edge (pt σ i) (pt σ j))
    (deg : ∀ i, T.deg i=(A.neighbors (pt σ i)).card) (q : Quotas T t) :
    P.TableOK (admissible t T r) e r.base r.stride := by
  obtain ⟨p,tr,h⟩ := fold
  rintro total bill ⟨l,m,n,F,D,lab,rfl,faces,ac,trimmed,keys⟩ _ lines
  obtain ⟨hn,fee,eq,due⟩ := readBill bill _ keys lines
  have s := subtotals act.ready act.bounds edges ac faces trimmed lab h pay fee due
  have b := budget pay q lab
  rw [earned (p:=p) (tr:=tr) σ _ deg] at b
  let L := actual T l m ∘ nm σ
  have hl (i) : L i<6 := (bucketSpec lab (numLt σ i)).2.1
  have all := everything act.ready (Orbit.minimum_ceiling act.minimal).le h hl
  have c := Int.cast_le (R:=ℝ) |>.mpr b
  rw [Int.cast_sum] at c
  have net : (((1000*((↑(∑ j ∈ range n, fee j):ℤ)-r.stride*n))+
      1000*((correction t r l m:ℤ)-r.base):ℤ):ℝ) ≤ 0 := by
    rw [Int.cast_add]
    exact (add_le_add s c).trans all
  have z := Int.cast_nonpos.mp net
  rw [eq,hn]
  omega

theorem claimTable (act : Actual A) (fold : ∃ p t, (Fold31.scheme p t).Valid)
    (pay : Pay t r e) (orient : Run.Orient A M) (g : Ground M t) (σ : Chart) :
    P.TableOK (admissible t (g.target σ) r) e r.base r.stride := by
  apply settle (σ:=σ) act fold pay _ _ (g.quotas σ)
  · intro i j h
    rcases orient with rfl|rfl <;> exact h.2.2
  · intro i
    rcases orient with rfl|rfl <;> exact congrArg Finset.card (A.nbr_eq _)

theorem facePrice {d : Pilot.Offer} (act : Actual A)
    (fold : ∃ p t, (Fold31.scheme p t).Valid)
    (pay : Pay t d.cost (printed d.faces d.nfaces)) :
    Solve.FacePrice A t (fun ask => ask d) := by
  intro M orient g seed u
  rintro T v ⟨σ,rfl,_⟩ _
  exact claimTable act fold pay orient g σ

end
end T31.Search.Packed.Wild.Settle
