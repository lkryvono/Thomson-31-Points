module
public import T31.R6.AnglesPack
public import T31.R6.Checks

@[expose] public section
namespace T31.Rims
open Wide CAP Vec
set_option maxHeartbeats 1300000
abbrev S : ℤ := 10000000000

structure Face3 where
  a : ℕ
  b : ℕ
  c : ℕ
namespace Face3
def small (f : Face3) := f.a<5 ∧ f.b<5 ∧ f.c<5
def next (f : Face3) : Face3 := ⟨f.b,f.c,f.a⟩
def pick (f : Face3) (d : ℕ) := if Nat.beq d 0 then f else if Nat.beq d 1 then f.next else f.next.next
def key (f : Face3) := 25*f.a + 5*f.b + f.c
def read (i : ℕ) : Face3 := ⟨i/25,(i/5)%5,i%5⟩
theorem hit {f : Face3} (h : f.small) : read f.key = f := by
  obtain ⟨a,b,c⟩ := f
  simp only [small] at h
  simp [read,key];omega
theorem index {f : Face3} (h : f.small) : f.key < Vec.n := by
  unfold small at h;unfold key Vec.n;omega
theorem read_small {i : ℕ} (h : i<Vec.n) : (read i).small := by
  unfold Vec.n at h;simp [small,read];omega
theorem small.rot {f : Face3} (h : f.small) : f.next.small := ⟨h.2.1,h.2.2,h.1⟩
theorem small.pick {f : Face3} (h : f.small) (d) : (f.pick d).small := by
  unfold Face3.pick;split_ifs
  · exact h
  · exact h.rot
  · exact h.rot.rot
end Face3

namespace Fan
def ids := [0,1,2,3,4,5]
def select (l : List ℕ) (k : ℕ) := l.getD k (l.headD 0)
structure Labels (B : Book) : Prop where
  picks : ∀ a, a<5 → ∀ k ∈ ids, select (B.labels a) k ∈ B.labels a
  all : ∀ a, a<5 → ∀ l ∈ B.labels a, ∃ k ∈ ids, select (B.labels a) k = l
  bound : ∀ a, a<5 → ∀ l ∈ B.labels a, 0 ≤ B.W l ∧ B.W l ≤ weightBound ∧
    0 ≤ B.Q l ∧ B.Q l ≤ weightBound

variable (B : Book)
def intercept (l b c : ℕ) : ℤ := A + S*(B.plane.C l b c + B.Q l)
def label (d k i : ℕ) := select (B.labels ((Face3.read i).pick d).a) k
def tilt (d k i : ℕ) :=
  let f := (Face3.read i).pick d
  (intercept B (label B d k i) f.b f.c).toNat
def wt (d k i : ℕ) := (B.W (label B d k i)).toNat
def rate (d k : ℕ) : Aff := ⟨pack (tilt B d k) n,pack (wt B d k) n⟩
def rates (d : ℕ) := ids.map (rate B d)
variable {B} {a l k : ℕ}

theorem tilt_bound (h : Labels B) (ha : a<5) (m : l ∈ B.labels a) (b c : ℕ) :
    (floorA:ℤ) ≤ intercept B l b c ∧ intercept B l b c ≤ U := by
  obtain ⟨_,_,u,v⟩ := h.bound a ha l m
  have sm : B.cv l b c < 4398046511104 := slot_lt 42 _ _
  change (floorA:ℤ) ≤ (A:ℤ)+S*((B.cv l b c:ℤ)-bias+B.Q l) ∧
    (A:ℤ)+S*((B.cv l b c:ℤ)-bias+B.Q l) ≤ U
  unfold weightBound at *
  norm_num [A,Vec.U,floorA,S,bias];omega

theorem data_ok (h : Labels B) (d) (m : k ∈ ids) :
    (rate B d k).Good ∧ ∀ j, j<n →
      let f := (Face3.read j).pick d
      let l := label B d k j
      (atL (rate B d k).x j:ℤ) = intercept B l f.b f.c ∧ (atL (rate B d k).w j:ℤ) = B.W l := by
  have lab (i) (hi : i<n) := h.picks _ ((Face3.read_small hi).pick d).1 k m
  have b (i) (hi : i < n) := tilt_bound h ((Face3.read_small hi).pick d).1 (lab i hi)
    ((Face3.read i).pick d).b ((Face3.read i).pick d).c
  have t (i) (hi : i<n) := h.bound _ ((Face3.read_small hi).pick d).1 _ (lab i hi)
  have f : ∀ i, i<n → tilt B d k i ≤ U := fun i hi => Int.toNat_le.mpr (b i hi).2
  have g : ∀ i, i<n → wt B d k i ≤ weightBound := fun i hi => Int.toNat_le.mpr (t i hi).2.1
  obtain ⟨x,xe⟩ := fits _ f (by decide) (pack_ok _ _)
  obtain ⟨w,we⟩ := fits _ g (by decide) (pack_ok _ _)
  simp only [Aff.Good,rate]
  refine ⟨⟨x,w,?_⟩,?_⟩
  · intro j hj
    change floorA ≤ atL (pack (tilt B d k) n) j
    rw [xe j hj]
    have e (z : ℤ) (e : floorA ≤ z) : floorA ≤ z.toNat := by omega
    exact e _ (b j hj).1
  · intro j hj
    rw [xe _ hj,we _ hj]
    exact ⟨Int.toNat_of_nonneg ((Int.natCast_nonneg _).trans (b j hj).1),
      Int.toNat_of_nonneg (t j hj).1⟩

theorem good (h : Labels B) (d : ℕ) : ∀ p ∈ rates B d, p.Good := by
  intro p hp
  obtain ⟨k,m,rfl⟩ := List.mem_map.mp hp
  exact (data_ok h d m).1

theorem angular (h : Labels B) {d j : ℕ} (hj : j<n) {f : Face3}
    (hf : (Face3.read j).pick d = f) (hl : l ∈ B.labels f.a) :
    ∃ p ∈ rates B d, (atL p.x j:ℤ) = intercept B l f.b f.c ∧ (atL p.w j:ℤ) = B.W l := by
  obtain ⟨k,hk,hkl⟩ := h.all _ (show f.a<5 from hf ▸ ((Face3.read_small hj).pick d).1) l hl
  refine ⟨_,List.mem_map.mpr ⟨k,hk,rfl⟩,?_⟩
  simpa only [label,hf,hkl] using (data_ok h d hk).2 j hj
end Fan
end T31.Rims
