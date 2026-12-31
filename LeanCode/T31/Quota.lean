module
meta import T31Reader
public import T31.Layout

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 750000
namespace T31.Search.Packed
structure Profile (t : Tables31) : Prop where
  bound : ∀ g, classCount t g ≤ 31
  single : t.d8 ≤ 1

def Occupied (v : View) := ∀ j, v.lab j ≠ 0 → j<v.n

variable {i j g : Nat} {t : Tables31} {v : View} {d : Edit} {T : Target}
theorem atLabel (e : Encoded t (payload d.s i) v) (hj : j<32) (lo : 4≤g) (hg : g≤7) :
    bit (d.L g) i j = true ↔ v.lab j = g := by
  rw [e.labels _ _ (by omega)]
  have q : g=4 ∨ g=5 ∨ g=6 ∨ g=7 := by omega
  rcases q with rfl|rfl|rfl|rfl <;>
    exact ⟨fun h => ⟨hj,h⟩,fun ⟨_,h⟩ => h⟩

theorem atEight (e : Encoded t (payload d.s i) v) (p : Profile t) (hi : i<d.w) (hj : j<32) :
    bit (d.L8 t) i j = true ↔ v.lab j = 8 := by
  have sm := p.single
  rw [Edit.L8,repeatBit hi hj (by omega),e.labels _ _ (by decide),labelBit]
  rcases (show t.d8=0 ∨ t.d8=1 by omega) with z|z
  · simp [z]
  · rw [z,show (1:Nat)=2^0 by rfl,Nat.testBit_two_pow]
    simp [eq_comm]

theorem atUsed (e : Encoded t (payload d.s i) v) (hi : i<d.w) (hj : j<31) :
    bit d.U i j = true ↔ j<v.n := by
  rw [Edit.U,aggBit (by decide),e.used]
  exact ⟨fun ⟨k,hk,h⟩ => ⟨k,(atEdge e hi hk hj).mp h⟩,
    fun ⟨k,h⟩ => ⟨k,adjLow e h,(atEdge e hi (adjLow e h) hj).mpr h⟩⟩

theorem atCount (e : Encoded t (payload d.s i) v) (hi : i<d.w)
    (occ : Occupied v) (sz : v.n≤31) (lo : 4≤g) (hg : g≤7) :
    lane (count d.w (d.L g)) i = ((List.range v.n).filter (fun j => v.lab j == g)).length := by
  rw [popExact hi]
  apply List.Perm.length_eq
  apply (List.perm_ext_iff_of_nodup (List.nodup_range.filter _) (List.nodup_range.filter _)).mpr
  intro k
  rw [List.mem_filter,List.mem_filter,List.mem_range,List.mem_range,beq_iff_eq]
  constructor
  · rintro ⟨h,b⟩
    have a := (atLabel e h lo hg).mp b
    exact ⟨occ k (by omega),a⟩
  · rintro ⟨h,a⟩
    have k32 : k<32 := by omega
    exact ⟨k32,(atLabel e k32 lo hg).mpr a⟩

theorem atFree (e : Encoded t (payload d.s i) v) (hi : i<d.w)
    (occ : Occupied v) (sz : v.n≤31) (p : Profile t) (lo : 4≤g) (hg : g≤7) (hj : j<32) :
    bit (d.free t g) i j = true ↔ v.free g := by
  have sm := p.bound g
  have m : classCount t g < 4294967296 := by omega
  have x : Small d.w (ones31 d.w * classCount t g) := by
    intro k hk
    rw [laneRepeat hk m]
    omega
  rw [Edit.free,testOver hi hj (repeatSmall _ m) x (countSmall _ _),laneRepeat hi m,
    atCount e hi occ sz lo hg,decide_eq_true_eq,e.quota]

end T31.Search.Packed
