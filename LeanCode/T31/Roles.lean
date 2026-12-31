module
public import T31.Debt
public import T31.Adjust

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One
open Finset Cert CaseGeometry
noncomputable section

def idP (e : Pair31) := pid e.1 e.2
def roleP (d : Data) (n : Pair31) := role d (idP n)
def Active (d : Data) := (range 87).filter (fun e => linked d e = true)
def independentPrice (d : Data) (n : Pair31) := (idleN d (idP n):ℝ)/scale

theorem idP_eq (e : Pair31) (h : e.1 < e.2) :
    idP e = e.2.val*(e.2.val+1)/2+e.1.val := by
  rw [idP,pid,show Nat.ble e.1 e.2 = true from Nat.ble_eq_true_of_le h.le]
  rfl
theorem idP_lt {n m : Pair31} (h : n.1 < n.2) (k : m.1 < m.2) (r : n.2 < m.2) :
    idP n < idP m := by
  rw [idP_eq n h,idP_eq m k]
  change n.1.val < n.2.val at h
  change n.2.val < m.2.val at r
  have z := Nat.mul_le_mul (show n.2.val+1 ≤ m.2.val from r)
    (show n.2.val+1+1 ≤ m.2.val+1 by omega)
  rw [show (n.2.val+1)*(n.2.val+1+1) = n.2.val*(n.2.val+1)+2*(n.2.val+1) by ring] at z
  omega
theorem idP_inj {n m : Pair31} (h : n.1 < n.2) (k : m.1 < m.2) (eq : idP n = idP m) :
    n=m := by
  rcases lt_trichotomy n.2 m.2 with l|l|l
  · exact False.elim ((idP_lt h k l).ne eq)
  · rw [idP_eq n h,idP_eq m k,l] at eq
    exact Prod.ext (Fin.ext (Nat.add_left_cancel eq)) l
  exact False.elim ((idP_lt k h l).ne eq.symm)

theorem role_trichotomy {d : Data} (ht : topology d = true) {n : Pair31}
    (h : n.1 < n.2) (ne : isEdge (roleP d n) = false) :
    let r := roleP d n
    r = 0 ∨ (r = 1 ∧ Nat.land (mask d n.1) (mask d n.2) = 0) ∨
      (128 ≤ r ∧ r ≤ 214 ∧ opp d (r-128) = idP n) := by
  unfold topology at ht
  simp only [Bool.and_eq_true] at ht
  have t := forall_ok (forall_ok ht.1.1.2 n.2 n.2.isLt) n.1 h
  have p := unbind t
  have u := unbind p
  have y := (Bool.and_eq_true_iff.mp u).2
  unfold roleP idP at ne
  simp only [ne,Bool.cond_false,Bool.or_eq_true,Bool.and_eq_true,Nat.beq_eq,Nat.ble_eq] at y
  rcases y with (a|a)|a
  · exact Or.inl a
  · exact Or.inr (Or.inl a)
  exact Or.inr (Or.inr ⟨a.1.1,a.1.2,a.2⟩)

structure Assignment (d : Data) (v : ℕ → Pair31) : Prop where
  sorted : ∀ e ∈ Active d, (v e).1 < (v e).2
  source : ∀ e ∈ Active d, idP (v e) = opp d e

variable {d : Data} {Y : Config} {A : Faceted Y} {v : ℕ → Pair31}

theorem Assignment.used (a : Assignment d v) (e : ℕ) (he : e ∈ Active d) :
    roleP d (v e) = 128+e := by
  rw [roleP,a.source e he,Nat.add_comm]
  exact Nat.eq_of_beq_eq_true (mem_filter.mp he).2

theorem Assignment.leftover (ht : topology d = true) (code : Matches A d)
    (a : Assignment d v) :
    T31.Face.nonedges A \ (Active d).image v =
      T31.Face.Pairs.filter (fun n => roleP d n ≤ 1) := by
  ext n
  rw [mem_sdiff,T31.Face.nonedge_mem,mem_filter,T31.Face.pair_mem]
  constructor
  · rintro ⟨⟨lt,ne⟩,absent⟩
    refine ⟨lt,?_⟩
    have test : isEdge (roleP d n) = false := Bool.eq_false_iff.mpr (fun z => ne ((code _ _ lt.ne).mp z))
    rcases role_trichotomy ht lt test with r|⟨r,_⟩|⟨l,u,g⟩
    · omega
    · omega
    let e := roleP d n-128
    have ok : e ∈ Active d := by
      exact mem_filter.mpr ⟨mem_range.mpr (by unfold e; omega),Nat.beq_eq.mpr
        (show role d (opp d e) = e+128 by rw [g]; change roleP d n = e+128; unfold e; omega)⟩
    exact False.elim (absent (mem_image.mpr ⟨e,ok,idP_inj (a.sorted e ok) lt ((a.source e ok).trans g)⟩))
  rintro ⟨lt,r⟩
  refine ⟨⟨lt,fun z => ?_⟩,?_⟩
  · have l : 2 ≤ roleP d n := Nat.le_of_ble_eq_true (Bool.and_eq_true_iff.mp ((code _ _ lt.ne).mpr z)).1
    omega
  intro t
  obtain ⟨e,he,rfl⟩ := mem_image.mp t
  rw [a.used _ he] at r
  omega

theorem Assignment.paid (ht : topology d = true) (code : Matches A d) (a : Assignment d v)
    (pay : total d = true) :
    (d.free:ℝ)/scale = ∑ n ∈ T31.Face.nonedges A \ (Active d).image v, independentPrice d n := by
  unfold independentPrice
  rw [a.leftover ht code,← (read_total pay).1,frN,pairN_cast,← pairs_all,← sum_div,sum_filter]
  apply congrArg (fun z : ℝ => z/scale)
  apply sum_congr rfl
  intro e _
  by_cases h : roleP d e ≤ 1
  · simp [h,idP]
  have n : Nat.ble (role d (pid e.1 e.2)) 1 = false :=
    Bool.eq_false_iff.mpr (fun z => h (Nat.le_of_ble_eq_true z))
  simp [idleN,n,h]
end
end T31.One
