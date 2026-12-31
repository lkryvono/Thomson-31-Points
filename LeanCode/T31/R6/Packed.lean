module
public import T31.R6.Dag
public import T31.R5.Packed

@[expose] public section

/-! A packet can spend its own margin on any discarded ball by passing T = 0
to the box checker, even with a nonzero multiplier. No comparison of a receipt
margin to the small difference between cap and the reference energy is required. -/
namespace T31.Assembly
open CaseGeometry Thomson31
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
noncomputable section

def Guarded (D : Cert.Data) :=
  D.mu = 0 ∨ D.T = 0 ∨ ∃ k l, Ball.Cert.Packed.bound k l D.W D.C D.T = true

theorem onPack {d : Parameters} (hd : IsReference d) {Y : Config} (A : Faceted Y)
    (hy : minimizes Y) (g : Ready31 A) {q : Cert.B4.Pack}
    (ok : Cert.B4.check q = true) (code : One.HasCode A q.r.d)
    (box : One.Box Y q.r.d) (test : One.Lane.FaceTests q Y) (paid : Guarded q.r.d) :
    T31.Congruent Y (X d) := by
  by_contra neq
  have st := stationary_of_minimizes hy
  have c := Orbit.minimum_ceiling hy
  have pt : One.PairTest A := T31.common_for_classify A hy (T31.p3 Y hy st c) g
  have l := One.energy_of_tests g code pt test box ok
  have bad : 0 < (q.r.d.mu:ℝ) / One.scale *
      (q.r.d.T / One.scale - Ball.Cert.Packed.dist q.r.d.C Y) := by linarith only [c,l]
  rcases paid with zero | small | ⟨k,w,h⟩
  · rw [zero,Nat.cast_zero,zero_div,zero_mul] at bad
    exact (lt_irrefl _ bad)
  · have nn : 0 ≤ Ball.Cert.Packed.dist q.r.d.C Y := by
      unfold Ball.Cert.Packed.dist Ball.pairSum
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
        split <;> first | exact sq_nonneg _ | exact le_rfl
    rw [small,Nat.cast_zero,zero_div] at bad
    exact bad.not_ge (mul_nonpos_of_nonneg_of_nonpos (by unfold One.scale; positivity)
      (sub_nonpos.mpr nn))
  have le : E Y ≤ E (X d) := by
    rw [E_eq,E_eq]
    exact hy.2 _ ((admissible_iff _).mpr hd.2.1)
  have ex := Ball.Cert.Packed.exterior (Ball.Cert.families k) h hd
    ((admissible_iff _).mp hy.1) st le
    (One.guard_sound g (One.start_top ok) code.graph box) neq
  exact bad.not_ge (mul_nonpos_of_nonneg_of_nonpos (by unfold One.scale; positivity)
    (sub_nonpos.mpr ex.le))

def PackedStamp (z : Cert.Stamp) :=
  ∃ q : Cert.B4.Pack, One.anchored z q.r.d = true ∧ Cert.B4.check q = true ∧
  (∀ {Y : Config} (A : Faceted Y), Ready31 A → One.HasCode A q.r.d →
    One.Box Y q.r.d → One.Lane.FaceTests q Y) ∧ Guarded q.r.d

def Resolved (s : Plan) (tree : ℕ → ProofTree) :=
  ∀ c ∈ s.ends, ∀ z ∈ (tree c).lib, PackedStamp z ∨ StampOK z

theorem settle (s : Plan) (tree : ℕ → ProofTree) (graphs : Graphs s tree)
    (paid : Resolved s tree) : Settled s := by
  intro d hd Y A a σ c h real
  obtain ⟨root,proof⟩ := graphs c h
  obtain ⟨z,hz,ρ,shape,inside⟩ := One.to_stamp a.ready real root proof
  obtain ⟨B,m⟩ := renumber ρ A a.minimal a.ready
  have move : One.Relabel A ρ B := by
    intro i j k face
    exact (m.tiles _).mpr (by simpa using face)
  apply original hd a.minimal ρ
  intro hy
  rcases paid c h z hz with ⟨q,anchor,ok,test,link⟩ | ⟨q,anchor,ok,test,link⟩
  · obtain ⟨code,box⟩ := One.bind_stamp anchor (One.start_top ok) m.ready move shape inside
    exact onPack hd B hy m.ready ok code box (test B m.ready code box) link
  obtain ⟨code,box⟩ := One.bind_stamp anchor (One.start_top ok) m.ready move shape inside
  apply onLeaf hd B hy m.ready
  refine ⟨q,ok,code,box,test B m.ready code box,?_⟩
  rcases link with no|⟨b,pass,win,val,bound⟩
  · exact Or.inl no
  exact Or.inr ⟨b,pass,win,val _,bound d hd⟩

end
end T31.Assembly
