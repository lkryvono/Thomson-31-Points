module
public import T31.Turns4

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One
open Finset Cert CaseGeometry
noncomputable section

structure Rates where
  B : ℕ → ℝ
  W : ℕ → ℝ  -- half the affine coefficient
  k : Pair31 → Label
  l : Pair31 → Label
  tr : ℕ → Transfer

def Rates.side (v : Rates) (d : Data) (Y : Config) (dr : ℕ) : ℝ :=
  let n := dr/2
  let e := ends d n
  let plus := dr%2=0
  let i := if plus then v.k e else v.l e
  residual d Y e.1 e.2 / 2 + (if plus then v.B n else -(v.B n)) -
    v.W n * corner Y e.1 e.2 i + vertexPrice Y (angRate d) e i +
    (if linked d n then (if v.k e < v.l e then (if plus then (v.tr n).left Y else (v.tr n).right Y) else (if plus then (v.tr n).right Y else (v.tr n).left Y)) else 0)

def Rates.cost (v : Rates) (d : Data) (Y : Config) (i : ℕ) :=
  ∑ j : Fin 3, v.side d Y (dir d i j)

def Rates.accounts (v : Rates) (d : Data) (Y : Config) (h : Checked d) : Accounts :=
  ⟨harmonicData d h,residual d Y,independentPrice d,Active d,v.tr,v.k,v.l,angRate d,
    fun e => v.W (sid d e),v.cost d Y⟩

theorem bill_eq (f : ℕ → ℝ) (s : List Cert.Face) (i : ℕ) :
    bill f i s = ∑ n ∈ range s.length, f (i+n) := by
  induction s generalizing i with
  | nil => simp [bill]
  | cons a t ih =>
    rw [bill,List.length_cons,sum_range_succ',ih]
    rw [add_comm, Nat.add_zero]
    apply congrArg (· + f i)
    exact sum_congr rfl fun n _ => congrArg f (by omega)

variable {d : Data} {Y : Config} {A : Faceted Y}
theorem sum_from_edges (hg : Ready31 A) (code : Matches A d)
    (ht : topology d = true) (f : Pair31 → ℝ) :
    ∑ i : Fin 87, f (ends d i) = ∑ e ∈ A.edges, f e := by
  have inj : Set.InjOn (ends d) (range 87) := by
    intro i hi j hj eq
    rw [← (ends_info ht (mem_range.mp hi)).2.2,← (ends_info ht (mem_range.mp hj)).2.2,eq]
  rw [← edges_eq ht code hg,sum_image inj]
  exact Fin.sum_univ_eq_sum_range (fun i => f (ends d i)) 87

def Rates.perEdge (v : Rates) (d : Data) (Y : Config) (e : Pair31) :=
  residual d Y e.1 e.2 - tilt Y v.k v.l (fun p => v.W (sid d p)) e +
    (vertexPrice Y (angRate d) e (v.k e) + vertexPrice Y (angRate d) e (v.l e))
def Rates.assigned (v : Rates) (d : Data) (Y : Config) (n : ℕ) :=
  if linked d n then (v.tr n).left Y + (v.tr n).right Y else 0

theorem Rates.cancel (v : Rates) (Y : Config) (ht : topology d = true) (n : Fin 87) :
    v.side d Y (2*n) + v.side d Y (2*n+1) =
    v.perEdge d Y (ends d n) + v.assigned d Y n := by
  have a : (2*n.val)/2 = n.val := by omega
  have b : (2*n.val+1)/2 = n.val := by omega
  have c : (2*n.val)%2=0 := by omega
  have k : (2*n.val+1)%2 ≠ 0 := by omega
  simp only [side,a,b,c,k,if_true,if_false,perEdge,assigned,tilt,(ends_info ht n.isLt).2.2]
  split_ifs <;> ring

theorem Rates.sum (v : Rates) (hg : Ready31 A) (code : Matches A d)
    (ht : topology d = true) (inc : Flags A v.k v.l)
    {s : List Cert.Face} (len : s.length = 58) :
    bill (v.cost d Y) 0 s =
      (∑ e ∈ A.edges, residual d Y e.1 e.2) -
      (∑ e ∈ A.edges, tilt Y v.k v.l (fun e => v.W (sid d e)) e) +
      (∑ i, angRate d i * spherical A i) +
      ∑ n ∈ Active d, ((v.tr n).left Y + (v.tr n).right Y) := by
  rw [bill_eq,len]
  simp only [zero_add]
  rw [← Fin.sum_univ_eq_sum_range]
  unfold cost
  rw [directions_sum ht]
  simp_rw [v.cancel Y ht]
  rw [sum_add_distrib,sum_from_edges hg code ht,Fin.sum_univ_eq_sum_range,Active,sum_filter]
  simp only [perEdge,assigned,sum_add_distrib,sum_sub_distrib]
  rw [← angle_sum_edges hg inc,sum_add_distrib]

structure LocalEstimate (q : B4.Pack) {Y : Config} (A : Faceted Y) (v : Rates) : Prop where
  flags : Flags A v.k v.l
  payee : Assignment q.r.d (fun e => (v.tr e).pair)
  nonneg : ∀ e ∈ A.edges, 0 ≤ v.W (sid q.r.d e)
  outer : ∀ n ∈ T31.Face.nonedges A, roleP q.r.d n ≤ 1 →
    independentPrice q.r.d n ≤ residual q.r.d Y n.1 n.2
  support : ∀ e ∈ Active q.r.d, (v.tr e).Support Y (residual q.r.d Y)
  faces : FaceRule q (v.cost q.r.d Y)

theorem rules {q : B4.Pack} {v : Rates} (hg : Ready31 A) (code : Matches A q.r.d)
    (ok : B4.check q = true) (p : LocalEstimate q A v) :
    LocalRules q A (v.accounts q.r.d Y (matrix_ok ok)) := by
  have ht := start_top ok
  have g := p.payee
  have rem := g.leftover ht code
  have len := (chain_lower p.faces (Bool.and_eq_true_iff.mp ok).2).1
  refine ⟨p.faces,g.used,g.sorted,p.support,?_,(g.paid ht code (total_ok ok)).le,?_,
    v.sum hg code ht p.flags (by omega),balance_paid ok,?_⟩
  · intro n hn
    change n ∈ T31.Face.nonedges A \ (Active q.r.d).image (fun e => (v.tr e).pair) at hn
    apply p.outer n (mem_sdiff.mp hn).1
    rw [rem] at hn
    exact (mem_filter.mp hn).2
  · intro e he
    obtain ⟨n,t,u⟩ := p.flags _ he
    exact ⟨n,t,u,p.nonneg e he⟩
  intro i j ij
  exact ⟨_,_,residual_eq q.r.d Y (matrix_ok ok) ij,c1_err _ _ _,c2_err _⟩

theorem local_lower {q : B4.Pack} {v : Rates} (hg : Ready31 A) (code : Matches A q.r.d)
    (ok : B4.check q = true) (p : LocalEstimate q A v) :
    cap + ball q.r.d Y < energy Y := lower hg code ok (rules hg code ok p)
end
end T31.One
