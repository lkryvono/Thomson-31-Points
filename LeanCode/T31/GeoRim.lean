module
meta import T31Reader
public import T31.GeoPatch

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
namespace T31.Search.Surface
open Hull27 Hull27.Atlas Finset Packed
open scoped Classical
noncomputable section

def Cycle (H : ℕ → Prop) (D : ℕ → ℕ → Prop) :=
  ∃ L : List ℕ, L.Nodup ∧ (∀ j, H j ↔ j∈L) ∧
    ∀ x y, (x,y)∈ring L ↔ H x ∧ H y ∧ D x y

structure Rings (v : View) : Prop where
  cycles : ∀ k, Cycle (v.hole k) (rim v)
  cover : ∀ i j, rim v i j → ∃ k, v.hole k i ∧ v.hole k j
  separate : ∀ k m i j, k≠m → v.hole k i → v.hole m i → v.hole k j → v.hole m j → i=j
  prefixH : ∃ n, n≤4 ∧ ∀ k, (∃ j, v.hole k j) ↔ k<n

structure Tips (v : View) (a b l r c h : ℕ) : Prop where
  bd : Boundary v a b l r h
  ne : a≠b
  ca : c≠a
  cb : c≠b
  triang : l=r → c=l
  whereC : (c<v.n ∧ v.hole h c) ∨ c=v.n
  acOld : v.adj a c ↔ c=l
  bcOld : v.adj b c ↔ c=r
  freeA : ¬v.dart c a
  freeB : ¬v.dart b c

variable {A : Hull27.Atlas} {t : Tables31} {σ : Chart} {i j k a b l r c h : ℕ}
    {v : View} {T : Target} {H : ℕ → Prop} {D : ℕ → ℕ → Prop} {L : List ℕ}

theorem Cycle.out (s : Cycle H D) (p : H i) : ∃ j, H j ∧ D i j := by
  obtain ⟨L,_,mem,step⟩ := s
  have act := (mem _).mp p
  rw [←ring_fst L] at act
  obtain ⟨⟨u,j⟩,q,rfl⟩ := List.mem_map.mp act
  exact ⟨j,((step u j).mp q).2⟩

theorem Cycle.rotate (s : Cycle H D) (aH : H a) (bH : H b) (ab : D a b) (ne : a≠b) :
    ∃ m : List ℕ, (a::b::m).Nodup ∧ (∀ j, H j ↔ j∈a::b::m) ∧
      ∀ x y, (x,y)∈ring (a::b::m) ↔ H x ∧ H y ∧ D x y := by
  obtain ⟨L,nd,mem,step⟩ := s
  obtain ⟨l,r,rfl⟩ := List.append_of_mem ((mem _).mp aH)
  have pm := List.perm_append_comm (l₁:=l) (l₂:=a::r)
  have nd' : (a::(r++l)).Nodup := pm.nodup_iff.mp nd
  have st (x y) : (x,y)∈ring (a::(r++l)) ↔ H x ∧ H y ∧ D x y :=
    (ring_rot l (a::r)).mem_iff.symm.trans (step x y)
  have occ (j) : H j ↔ j∈a::(r++l) := (mem j).trans pm.mem_iff
  have e := (st a b).mpr ⟨aH,bH,ab⟩
  generalize r ++ l = m at nd' st occ e
  cases m with
  | nil => simp [ring,steps,Ne.symm ne] at e
  | cons x m =>
    have eq : b=x := steps_unique nd' e (List.mem_cons_self ..)
    subst x
    exact ⟨m,nd',occ,st⟩

theorem Rings.low (s : Rings v) (R : Real T v) (p : v.hole k j) : j<v.n := by
  obtain ⟨u,_,d⟩ := (s.cycles k).out p
  exact (R.dom d.1).2

theorem routeOK {G : Ground A t} (R : Real (G.target σ) v)
    (all : ∀ x y, (x,y)∈ring L → rim v x y) :
    ∀ e∈route (pt σ) L, A.edge e.1 e.2 ∧ ¬Ink v σ e.1 e.2 ∧ Ink v σ e.2 e.1 := by
  intro e he
  obtain ⟨⟨x,y⟩,h,rfl⟩ := List.mem_map.mp he
  obtain ⟨p,q⟩ := all x y h
  have ed := R.edge p
  exact ⟨G.sphere.rev ed.2.2,fun e => q ((inkAt ed.2.1 ed.1).mp e),inkFrom σ R p⟩

theorem turnRim {G : Ground A t} (m : Painted A v σ) (R : Real (G.target σ) v)
    (rings : Rings v) (bd : Boundary v a b l r h)
    (e : c=(G.target σ).turn a b) (low : c≤v.n) :
    Tips v a b l r c h := by
  have q := turnTri R bd.base e
  have ne : a≠b := fun p => G.sphere.ne q.a.edge (congrArg _ p)
  have ca : c≠a := fun p => G.sphere.ne q.c.edge (congrArg _ p)
  have cb : c≠b := fun p => G.sphere.ne q.b.edge (congrArg _ p.symm)
  obtain ⟨L,_,mem,step⟩ := rings.cycles h
  have good := routeOK (L:=L) R (fun x y p => ((step x y).mp p).2.2)
  have hab := (step a b).mpr ⟨bd.first,bd.last,bd.base,bd.reverse⟩
  have hit : (pt σ a,pt σ b) ∈ route (pt σ) L :=
    List.mem_map_of_mem (f:=fun p : ℕ × ℕ => (pt σ p.1,pt σ p.2)) hab
  have fl := flux_route (pt σ) L
  have ha := (R.edge bd.base).2.1
  have hb := (R.edge bd.base).1
  have hc : c<31 := e.symm ▸ numLt σ (A.turn (pt σ a) (pt σ b))
  have meet : (c<v.n ∧ v.hole h c) ∨ c=v.n := by
    rcases lt_or_eq_of_le low with lt|eq
    · obtain ⟨u,p⟩ := (m.reached R G.pure lt).1
      obtain ⟨x,hx,y⟩ := same_hole G.sphere G.pure m.cov good fl hit
        ⟨u,by rw [q.a.next]; exact p⟩
      obtain ⟨⟨j,k⟩,ok,rfl⟩ := List.mem_map.mp hx
      rw [q.a.next] at y
      obtain ⟨jH,kH,_⟩ := (step _ _).mp ok
      rcases y with y|y
      · have d : j=c := pt_inj (lt_of_lt_of_le (rings.low R jH) R.size) hc y
        exact .inl ⟨lt,d ▸ jH⟩
      · have d : k=c := pt_inj (lt_of_lt_of_le (rings.low R kH) R.size) hc y
        exact .inl ⟨lt,d ▸ kH⟩
    · exact .inr eq
  have freeA : ¬v.dart c a := by
    intro p
    have d := m.cov.turn _ _ (inkFrom σ R p)
    rw [q.c.next] at d
    exact bd.reverse ((inkAt ha hb).mp d)
  have freeB : ¬v.dart b c := by
    intro p
    have d := m.cov.turn _ _ (inkFrom σ R p)
    rw [q.b.next] at d
    exact freeA ((inkAt hc ha).mp d)
  have atC (p : c<v.n) : v.hole h c := (meet.resolve_right (ne_of_lt p)).2
  have ac : v.adj a c ↔ c=l := by
    refine ⟨fun p => ?_,fun eq => .inl (((bd.left c).mp eq).2.1)⟩
    have dart := p.resolve_right freeA
    exact (bd.left c).mpr ⟨atC (R.dom dart).2,dart,freeA⟩
  have bc : v.adj b c ↔ c=r := by
    refine ⟨fun p => ?_,fun eq => .inr (((bd.right c).mp eq).2.1)⟩
    have dart := p.resolve_left freeB
    exact (bd.right c).mpr ⟨atC (R.dom dart).1,dart,freeB⟩
  refine ⟨bd,ne,ca,cb,?_,meet,ac,bc,freeA,freeB⟩
  intro eq
  have rb := (bd.right l).mp eq
  have la := (bd.left l).mp rfl
  exact e.trans (CoveredTriangle m R ⟨bd.base,bd.reverse⟩ rb.2 la.2)

end
end T31.Search.Surface
