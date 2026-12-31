module
public import T31.InitialPay
@[expose] public section
noncomputable section
namespace T31.Search.Surface.Invoice
open T31.CaseGeometry T31.Assembly T31.Rims T31.Census Finset Packed Packed.Star
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 22000
variable {Y : Config} {A : Faceted Y} {t : Tables31} {M : Hull27.Atlas} {σ : Chart}
    {c : Nat} {u : Nat → Nat} {v : Nat → Hull27.Label}
theorem chartDeg (o : Run.Orient A M) (g : Ground M t) (σ : Chart) (i : Nat) :
    (g.target σ).deg i=deg A (pt σ i) := by
  rcases o with rfl|rfl <;> exact congrArg Finset.card (A.nbr_eq _)

def turn (A : Faceted Y) (i : Hull27.Label) (rev : Bool) (x : Hull27.Label) :=
  if rev then A.atlas.turn i x else A.atlas.turn x i
theorem turnAt (o : Run.Orient A M) (g : Ground M t) (σ : Chart) (c : Nat) (f : Bool) :
    ∃ r, ∀ x, pt σ (around (g.target σ) c f x) = turn A (pt σ c) r (pt σ x) := by
  rcases o with rfl|rfl
  · exact ⟨f,fun x => by cases f <;> exact pt_nm _ _⟩
  · exact ⟨!f,fun x => by cases f <;> exact pt_nm _ _⟩
theorem moveOn {x : Hull27.Label} (w : Wheel A x v) {k : Nat}
    (j : Nat) (hj : j+1 < deg A x) (r : Bool) :
    let n := deg A x
    turn A x r (v ((k+(bif r then n-j else j))%n)) =
      v ((k+(bif r then n-(j+1) else j+1))%n) := by
  dsimp only
  rw [w.wrap,w.wrap]
  cases r
  · exact w.next _
  · change A.atlas.turn x (v (k+(deg A x-j)))=v (k+(deg A x-(j+1)))
    rw [show k+(deg A x-j)=k+(deg A x-(j+1))+1 by omega,w.back]
theorem startAt {x : Hull27.Label} (w : Wheel A x v) {k : Nat} (r : Bool) :
    let n := deg A x
    v k=v ((k+(bif r then n-0 else 0))%n) := by
  have ar (n : Nat) : (k + (bif r then n-0 else 0)) % n = k % n := by
    cases r
    · simp only [cond_false,Nat.add_zero]
    · simp only [cond_true,Nat.sub_zero,Nat.add_mod_right]
  exact (w.wrap k).symm.trans (congrArg v (ar (deg A x)).symm)
theorem runRim {x : Hull27.Label} (w : Wheel A x v) {k : Nat} (r : Bool)
    (F : Nat → Hull27.Label) (start : v k=F 0)
    (step : ∀ j, j+1 < deg A x → turn A x r (F j)=F (j+1)) :
    let n := deg A x
    ∀ j<n, F j=v ((k+(bif r then n-j else j))%n) := by
  dsimp only
  intro j hj
  induction j with
  | zero => exact start.symm.trans (startAt w r)
  | succ j ih =>
    rw [←step j hj,ih (Nat.lt_of_succ_lt hj)]
    exact moveOn w j hj r
theorem rotation (o : Run.Orient A M) (g : Ground M t) (cy : Cyclic (g.target σ) c u)
    (w : Wheel A (pt σ c) v) :
    let n := deg A (pt σ c)
    ∃ k<n, ∃ rev : Bool, ∀ j<n,
      pt σ (u j) = v ((k+(bif rev then n-j else j))%n) := by
  let n := deg A (pt σ c)
  have dn : (g.target σ).deg c=n := chartDeg o g _ _
  have hn : 0<n := by
    have := g.sphere.degree (pt σ c)
    change 4≤(g.target σ).deg c at this
    omega
  have adj := cy.1.onRim (show 0<(g.target σ).deg c by omega)
  have hi : pt σ (u 0) ∈ A.neighbors (pt σ c) := by
    rw [←A.nbr_eq,Hull27.Atlas.mem_nbr]
    rcases o with rfl|rfl <;> exact adj.2.2
  rw [←w.entire] at hi
  obtain ⟨k,lk,start⟩ := mem_image.mp hi
  obtain ⟨_,f,e⟩ := cy
  obtain ⟨r,a⟩ := turnAt o g σ c f
  refine ⟨k,mem_range.mp lk,r,?_⟩
  apply runRim w r (fun j => pt σ (u j)) start
  intro j hj
  have js : j+1 < (g.target σ).deg c := dn.symm ▸ hj
  have step := e j (Nat.lt_of_succ_lt js)
  rw [Nat.mod_eq_of_lt js] at step
  exact (a _).symm.trans (congrArg (pt σ) step)
end T31.Search.Surface.Invoice
end
