module
public import T31.Under13
public import T31.GeoSite
public import T31.Pilot.Surface
@[expose] public section
noncomputable section
namespace T31.Search.Surface.Invoice
open T31.CaseGeometry Finset Packed Packed.Star
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000

def occurrences (r : Nat) : Nat → Nat → Nat
 | 0,_ => 0
 | h+1,w => occurrences r h (w/6) + (bif Nat.beq (w%6+3) r then 1 else 0)

theorem unpack (r : Nat) (f : Nat → Nat) (n : Nat)
    (ok : ∀ i<n, 4≤f i ∧ f i≤8) :
    occurrences r n (numeral (fun i => f i-3) n) =
      ((range n).filter (fun i => f i = r)).card := by
  induction n with
  | zero => simp [occurrences]
  | succ n ih =>
    rw [occurrences,numeral]
    have h := ok n (by omega)
    have root : ∀ a : Nat, (a*6 + (f n-3))/6=a := by intro;omega
    have last : ∀ a : Nat, (a*6 + (f n-3))%6 + 3=f n := by intro;omega
    rw [root,last,ih (fun i hi => ok i (by omega)),range_add_one,filter_insert]
    by_cases v : f n=r
    · simp [v,show Nat.beq r r=true from Nat.beq_eq.mpr rfl]
    · have a : Nat.beq (f n) r = false := Bool.eq_false_iff.mpr (fun z => v (Nat.beq_eq.mp z))
      simp [v,a]

variable {A : Hull27.Atlas} {t : Tables31} {σ : Chart} {c : Nat} {u : Nat → Nat}
theorem nearbyCount (g : Ground A t) (i : c<31) (h : Cyclic (g.target σ) c u) (n : Nat) :
    occurrences n ((g.target σ).deg c)
      (numeral (fun j => (g.target σ).deg (u j)-3) ((g.target σ).deg c)) =
    (nearby A n (pt σ c)).card := by
  rw [unpack n (fun j => (g.target σ).deg (u j)) _ (fun j b => (g.target σ).degrees _ (h.1.bound _ b))]
  apply card_bij (fun j _ => pt σ (u j))
  · intro j bj
    obtain ⟨p,q⟩ := mem_filter.mp bj
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,q⟩,(h.1.onRim (mem_range.mp p)).2.2⟩
  · intro j bj k bk e
    have m := mem_range.mp (mem_filter.mp bj).1
    have l := mem_range.mp (mem_filter.mp bk).1
    have r := pt_inj (h.1.bound _ m) (h.1.bound _ l) e
    rcases lt_trichotomy j k with p|p|p
    · exact (h.1.distinct _ _ p l r).elim
    · exact p
    · exact (h.1.distinct _ _ p m r.symm).elim
  · intro y hy
    obtain ⟨p,q⟩ := mem_filter.mp hy
    have d := (mem_filter.mp p).2
    have e : (g.target σ).adj c (nm σ y) := ⟨i,numLt _ _,by simpa using q⟩
    obtain ⟨j,b,r⟩ := (h.1.rim _ (numLt _ _)).mp e
    have v := congrArg (pt σ) r.symm
    rw [pt_nm] at v
    exact ⟨j,mem_filter.mpr ⟨mem_range.mpr b,show (A.nbr (pt σ (u j))).card=n by rw [v];exact d⟩,v⟩

def scaled (x : Nat) := 840*x
def rootCost (r b site h w x : Nat) :=
  let k := occurrences r h w
  if site=0 then b*scaled x else if h=r then 0 else
    if site=1 then b*scaled x/max k 1 else if k=0 then scaled x else 0
variable {seed : Hull27.Label} {v : Nat → Hull27.Label}
theorem isWeighted (g : Ground A t) (q : Numbered A seed (center t) σ v)
    (atRoot : (A.nbr seed).card=center t) (i : c<31) (h : Cyclic (g.target σ) c u) (s : Hull27.Label → Nat) :
    rootCost (center t) (classCount t (center t)) (location t c) ((g.target σ).deg c)
      (numeral (fun j => (g.target σ).deg (u j)-3) ((g.target σ).deg c)) (s (pt σ c)) =
      weighted A (center t) (fun j => scaled (s j)) seed (pt σ c) := by
  have b : 4≤center t ∧ center t≤8 := by unfold center;split_ifs <;> decide
  unfold rootCost
  rw [nearbyCount g i h,q.site g i,←g.totals _ b.1 b.2]
  unfold weighted
  by_cases a : pt σ c=seed
  · simp [a]
  · by_cases e : A.edge (pt σ c) seed
    · have one : 1 ≤ (nearby A (center t) (pt σ c)).card :=
        Finset.card_pos.mpr ⟨seed,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,atRoot⟩,e⟩⟩
      simp [a,e,Ground.target,max_eq_left one]
    · simp [a,e,Ground.target]

end T31.Search.Surface.Invoice
end
