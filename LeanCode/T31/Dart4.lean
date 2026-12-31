module
public import T31.Roles

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One
open Finset Cert CaseGeometry
noncomputable section

def hat174 : ℕ := Nat.div (Nat.pred (Nat.pow 256 174)) 255
def dart (d : Data) (i : ℕ) := atN d.F 8 i
theorem basic174 : every (fun i => Nat.beq (atN hat174 8 i) 1) 174 = true := by decide +kernel

theorem dart_count {d : Data} (ht : topology d = true) {k : ℕ} (h : k<174) :
    ∑ i : Fin 174, (if dart d i=k then 1 else 0 : ℕ) = 1 := by
  have eq := Nat.eq_of_beq_eq_true (Bool.and_eq_true_iff.mp ht).2
  rw [sigma_fin] at eq
  have hw : (∑ i : Fin 174, 1*((2:ℕ)^8)^(dart d i)) = hat174 := by
    refine Eq.trans (sum_congr rfl fun i _ => ?_) eq
    simp only [dart,Nat.shiftLeft_eq',Nat.shiftLeft_eq,pow_mul,show ∀ x y, Nat.mul x y = x*y from fun _ _ => rfl]
  have z := pick (fun _ : Fin 174 => 1) (fun i => dart d i) (w:=8) (by simp) k
  rw [hw] at z
  exact z.symm.trans (Nat.eq_of_beq_eq_true (forall_ok basic174 _ h))

theorem dart_exists {d : Data} (ht : topology d = true) (k : ℕ) (h : k < 174) :
    ∃ i : Fin 174, dart d i = k := by
  by_contra! no
  have z := dart_count ht h
  simp [no] at z

theorem dart_sum {d : Data} (ht : topology d = true) (f : ℕ → ℝ) :
    ∑ i : Fin 174, f (dart d i) = ∑ i : Fin 174, f i := by
  choose v hv using (fun k : Fin 174 => dart_exists ht k k.isLt)
  have inj : Function.Injective v := by
    intro i j e
    apply Fin.ext
    rw [← hv,← hv j,e]
  let e := Equiv.ofBijective v ((Finite.injective_iff_bijective).mp inj)
  rw [← Equiv.sum_comp e (fun i : Fin 174 => f (dart d i))]
  exact sum_congr rfl fun i _ => congrArg f (hv i)

theorem split_sum (n m : ℕ) (f : ℕ → ℝ) :
    ∑ i : Fin (n*m), f i = ∑ j : Fin n, ∑ k : Fin m, f (m*j.val+k.val) := by
  rw [← Equiv.sum_comp finProdFinEquiv (fun i : Fin (n*m) => f i),Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  exact congrArg f (Nat.add_comm k.val (m*j.val))

theorem directions_sum {d : Data} (ht : topology d = true) (f : ℕ → ℝ) :
    ∑ i : Fin 58, ∑ k : Fin 3, f (dir d i k) =
    ∑ e : Fin 87, (f (2*e.val) + f (2*e.val+1)) := by
  have q := dart_sum ht f
  apply Eq.trans (split_sum 58 3 (fun i => f (dart d i))).symm
  apply q.trans
  rw [show 174 = 87*2 by decide,split_sum]
  simp [Fin.sum_univ_two]

theorem edge_info {d : Data} (ht : topology d = true) {e : ℕ} (he : e < 87) :
    field d e 0 < field d e 1 ∧ field d e 1 < 31 ∧
    role d (pid (field d e 0) (field d e 1)) = e+2 := by
  have t := forall_ok (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ht).1).1).1 e he
  have a := unbind t
  have b := unbind a
  simp only [Nat.blt_eq,Nat.beq_eq,Nat.ble_eq,Bool.and_eq_true] at b
  exact ⟨b.1.1.1,Nat.lt_succ_of_le b.1.1.2,b.1.2⟩

def sid (d : Data) (e : Pair31) := roleP d e-2
def ends (d : Data) (n : ℕ) : Pair31 := (Fin.ofNat 31 (field d n 0),Fin.ofNat 31 (field d n 1))
theorem ends_eq {d : Data} (ht : topology d = true) {n : ℕ} (hn : n < 87) :
    (ends d n).1.val = field d n 0 ∧ (ends d n).2.val = field d n 1 := by
  obtain ⟨l,u,_⟩ := edge_info ht hn
  exact ⟨Nat.mod_eq_of_lt (l.trans u),Nat.mod_eq_of_lt u⟩

theorem ends_info {d : Data} (ht : topology d = true) {n : ℕ} (hn : n<87) :
    (ends d n).1 < (ends d n).2 ∧ roleP d (ends d n) = n+2 ∧ sid d (ends d n) = n := by
  obtain ⟨l,_,r⟩ := edge_info ht hn
  obtain ⟨a,b⟩ := ends_eq ht hn
  have s : roleP d (ends d n) = n+2 := by rwa [roleP,idP,a,b]
  exact ⟨show (ends d n).1.val < (ends d n).2.val by rwa [a,b],s,by rw [sid,s,Nat.add_sub_cancel]⟩
theorem edges_eq {d : Data} {Y : Config} {A : Faceted Y} (ht : topology d = true)
    (code : Matches A d) (hg : Ready31 A) : (range 87).image (ends d) = A.edges := by
  have inj : Set.InjOn (ends d) (range 87) := by
    intro i hi j hj eq
    rw [← (ends_info ht (mem_range.mp hi)).2.2,← (ends_info ht (mem_range.mp hj)).2.2,eq]
  apply eq_of_subset_of_card_le _ (by rw [card_image_of_injOn inj,card_range,hg.edges])
  intro e he
  obtain ⟨n,hn,rfl⟩ := mem_image.mp he
  obtain ⟨lt,r,_⟩ := ends_info ht (mem_range.mp hn)
  refine (T31.Face.edge_mem A _).mpr ⟨lt,(code _ _ lt.ne).mp ?_⟩
  change isEdge (roleP d (ends d n)) = true
  rw [r,isEdge,Bool.and_eq_true,Nat.ble_eq,Nat.ble_eq]
  have := mem_range.mp hn
  omega
end
end T31.One
