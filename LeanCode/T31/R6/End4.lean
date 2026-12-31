module
public import T31.R6.Ledger
public import T31.X3Route
public import T31.Single4

@[expose] public section

namespace T31.Assembly
open CaseGeometry Thomson31
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
noncomputable section
/-- An end cover can use a separate numbering per leaf. The certificate checks
apply to that numbering, while the conclusion refers to the original minimizer. -/
def Leaf (d : Parameters) {Y : Config} (A : Faceted Y) :=
  ∃ q : Cert.B4.Pack, Cert.B4.check q = true ∧ One.HasCode A q.r.d ∧
    One.Box Y q.r.d ∧ One.Lane.FaceTests q Y ∧
    (q.r.d.mu = 0 ∨ ∃ b : Ball.Receipt (Fin 3),
      Ball.checkReceipt Ball.Audit.db b = true ∧
      b.bounds = Ball.Cert.Packed.windows q.r.d.W ∧
      (b.ts.map (·.value Y)).sum = One.ball q.r.d Y ∧
      (b.margin:ℝ)/10^11 + E (X d) ≤ One.cap)
def TreeCover (s : Plan) :=
  ∀ {d : Parameters}, IsReference d → ∀ {Y : Config} (A : Faceted Y), Actual A →
    ∀ {σ code}, code ∈ s.ends → Labels.Realizes A σ code →
    ∃ (ρ : Equiv.Perm Label) (B : Faceted (Y ∘ ρ)), Ready31 B ∧ Leaf d B

theorem onLeaf {d : Parameters} (hd : IsReference d) {Y : Config} (A : Faceted Y)
    (hy : minimizes Y) (g : Ready31 A) (leaf : Leaf d A) : T31.Congruent Y (X d) := by
  obtain ⟨q,ok,code,box,test,link⟩ := leaf
  have st := stationary_of_minimizes hy
  have c := Orbit.minimum_ceiling hy
  have pt : One.PairTest A := T31.common_for_classify A hy (T31.p3 Y hy st c) g
  rcases link with zero | ⟨b,pass,windows,val,ref⟩
  · have l := One.energy_of_tests g code pt test box ok
    rw [zero,Nat.cast_zero,zero_div,zero_mul,sub_zero] at l
    exact (c.not_ge l.le).elim
  have le : E Y ≤ E (X d) := by
    rw [E_eq,E_eq]
    exact hy.2 _ ((admissible_iff _).mpr hd.2.1)
  exact One.single_receipt hd Ball.Cert.families b pass windows val ref
    ((admissible_iff _).mp hy.1) st le g code pt box test ok

theorem original {Y : Config} {d : Parameters} (hd : IsReference d) (hy : minimizes Y)
    (ρ : Equiv.Perm Label)
    (close : minimizes (Y ∘ ρ) → T31.Congruent (Y ∘ ρ) (X d)) :
    T31.Congruent Y (X d) := by
  have t : T31.Congruent (Y ∘ ρ) Y := ⟨LinearIsometryEquiv.refl ℝ _,ρ,fun _ => rfl⟩
  have m : minimizes (Y ∘ ρ) := ⟨admissible_congruent t hy.1,
    fun Z h => (energy_congruent t).trans_le (hy.2 Z h)⟩
  obtain ⟨R,σ,z⟩ := close m
  refine ⟨R,ρ.symm.trans σ,fun i => ?_⟩
  simpa only [Function.comp_apply,Equiv.apply_symm_apply,Equiv.trans_apply] using z (ρ.symm i)

theorem back {Y : Config} {d : Parameters} (hd : IsReference d) (hy : minimizes Y)
    (ρ : Equiv.Perm Label) (B : Faceted (Y ∘ ρ)) (g : Ready31 B) (leaf : Leaf d B) :
    T31.Congruent Y (X d) := by
  exact original hd hy ρ (fun m => onLeaf hd B m g leaf)

def Settled (s : Plan) :=
  ∀ {d : Parameters}, IsReference d → ∀ {Y : Config} (A : Faceted Y), Actual A →
    ∀ {σ code}, code ∈ s.ends → Labels.Realizes A σ code → T31.Congruent Y (X d)

theorem conclude (s : Plan) (cover : TreeCover s) : Settled s := by
  intro d hd Y A a σ c z h
  obtain ⟨ρ,B,gb,l⟩ := cover hd A a z h
  exact back hd a.minimal ρ B gb l

open Labels.Routing
theorem routed_by (s : Plan) (profile : ℕ → Plan) (r : Lists) (degrees : P11) (count : P12)
    (counts : Counts) (prices : ClassPrices profile) (tables : ClassTables profile)
    (search : Branches (attach s r) profile) (good : Good r)
    (edge : ∃ q T, Labels.TableOK Labels.edge1 q T)
    (near : ∃ q T, Labels.TableOK Labels.nearA q T)
    (cover : Settled s) : Classification := by
  intro d hd Y hy st A g
  have b := T31.p3 Y hy st (Orbit.minimum_ceiling hy)
  have m := degrees A hy b g
  have o := count A hy b g m
  have a : Actual A := ⟨hy,b,g,m,o⟩
  have live := Census.classify g m o (counts A a)
  obtain ⟨code,σ,mem,h⟩ := search A a live (a.prices _ (prices A a live))
    (tables A a live) (Search.Surface.rootCoverage g m o)
  rcases route good s code mem with z | ⟨P,mem,ok⟩
  · exact cover hd A a z h
  obtain ⟨p,T,hp⟩ := labels s r edge near _ mem
  have cost := ok hp g.geo b h
  linarith only [cost,Orbit.minimum_ceiling hy]

theorem routed (s : Plan) (profile : ℕ → Plan) (r : Lists) (degrees : P11) (count : P12)
    (counts : Counts) (prices : ClassPrices profile) (tables : ClassTables profile)
    (search : Branches (attach s r) profile) (good : Good r)
    (edge : ∃ q T, Labels.TableOK Labels.edge1 q T)
    (near : ∃ q T, Labels.TableOK Labels.nearA q T)
    (cover : TreeCover s) : Classification := by
  exact routed_by s profile r degrees count counts prices tables search good edge near (conclude s cover)
end
end T31.Assembly
