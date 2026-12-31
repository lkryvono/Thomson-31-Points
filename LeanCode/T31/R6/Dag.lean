module
public import T31.R6.Perm
public import T31.R6.End4
public import T31.RealRoot

@[expose] public section

namespace T31.Assembly
open CaseGeometry Thomson31
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
noncomputable section

/-- Uniform receipt for a checked leaf. Its graph and window hypotheses
are supplied by the DAG and relabelling theorem. -/
def StampOK (z : Cert.Stamp) :=
  ∃ q : Cert.B4.Pack, One.anchored z q.r.d = true ∧ Cert.B4.check q = true ∧
  (∀ {Y : Config} (A : Faceted Y), Ready31 A → One.HasCode A q.r.d →
    One.Box Y q.r.d → One.Lane.FaceTests q Y) ∧
  (q.r.d.mu = 0 ∨ ∃ b : Ball.Receipt (Fin 3),
    Ball.checkReceipt Ball.Audit.db b = true ∧ b.bounds = Ball.Cert.Packed.windows q.r.d.W ∧
    (∀ Y, (b.ts.map (·.value Y)).sum = One.ball q.r.d Y) ∧
    ∀ d, IsReference d → (b.margin:ℝ)/10^11 + E (X d) ≤ One.cap)

structure ProofTree where
  e : ℕ
  root : ℕ
  inv : Cert.Net.Inv
  lib : List Cert.Stamp
  branches : List (ℕ × Cert.Cut)
def Graphs (s : Plan) (tree : ℕ → ProofTree) :=
  ∀ c ∈ s.ends,
    let t := tree c
    One.labelsFit c t.e t.root = true ∧ Cert.Net.proveAll t.inv t.e t.root t.lib t.branches = true
def Sealed (s : Plan) (tree : ℕ → ProofTree) :=
  ∀ c ∈ s.ends, ∀ z ∈ (tree c).lib, StampOK z

theorem dag (s : Plan) (tree : ℕ → ProofTree) (graphs : Graphs s tree)
    (paid : Sealed s tree) : TreeCover s := by
  intro d hd Y A a σ c h real
  obtain ⟨root,proof⟩ := graphs c h
  obtain ⟨z,hz,ρ,shape,inside⟩ := One.to_stamp a.ready real root proof
  obtain ⟨q,anchor,ok,test,link⟩ := paid c h z hz
  obtain ⟨B,m⟩ := renumber ρ A a.minimal a.ready
  have move : One.Relabel A ρ B := by
    intro i j k face
    exact (m.tiles _).mpr (by simpa using face)
  obtain ⟨code,box⟩ := One.bind_stamp anchor (One.start_top ok) m.ready move shape inside
  refine ⟨ρ,B,m.ready,q,ok,code,box,test B m.ready code box,?_⟩
  rcases link with no|⟨b,pass,win,val,bound⟩
  · exact Or.inl no
  exact Or.inr ⟨b,pass,win,val _,bound d hd⟩
end
end T31.Assembly
