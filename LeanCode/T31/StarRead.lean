module
meta import T31Reader
public import T31.StarGroup

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option maxRecDepth 20000
namespace T31.Search.Packed.Star
noncomputable section

variable {a : Job} {k i j c h g : Nat} {s : State31} {t : Tables31} {d : Data31}
  {b : Size31} {T : Target} {v : View} {row : Row}

theorem certify (pf : Profile t) (st : Strip s) (cl : Clean s)
    (ok : (computeBill t b d s).bad=0) : Sound (input t b d s) := by
  rw [(billRel _ _ _ _).1] at ok
  exact ⟨checks ok,st.fill _ _,pf,spread_clean cl _ _,wordMask _,wordMask _⟩

theorem confirm {a : Job} (C : Sound a) (c : Col) : FitsWord a.w (col a.s c) := by
  apply fitsOf
  intro j hj
  apply C.clean c
  rw [C.active]
  exact noHigh (repeatSmall a.w (by decide : 4294967295<4294967296)) hj

structure Reads (a : Job) (i : Nat) (T : Target) (v : View) (row : Row) : Prop where
  ok : Sound a
  width : i<a.w
  read : agreesAt row a.s i
  proper : Proper T a.t v
  enc : Encoded a.t row v

theorem readAt (C : Sound (input t b d s)) (cl : Clean s) (p : Proper T t v)
    (e : Encoded t row v) (q : agreesAt row s k) (re : Entry (input t b d s) k i c) :
    Reads (input t b d s) i T v row ∧ lane (input t b d s).s.lane i = lane s.lane k := by
  have sm : Same s k (spreadStars s b) i :=
    sameRun cl re.live re.start re.width re.block C.active
  refine ⟨⟨C,re.width,q.move sm,p,e⟩,?_⟩
  apply laneExt (laneLt _ _) (laneLt _ _)
  intro j hj
  rw [laneBit _ _ hj,laneBit _ _ hj]
  exact (sm .lane _ hj).symm

namespace Reads
variable (p : Reads a i T v row)
include p

theorem rowRead (hj : j<31) (hh : h<31) :
    bit (rows a.s j) i h=true ↔ v.dart j h := by
  have keepQ : ∀ q : Fin 31, keep (qCol q.val)=true := by decide +kernel
  have eq := p.read (qCol j) (keepQ ⟨j,hj⟩) ⟨h,by omega⟩
  rw [rows,if_pos hj,p.enc.rows,and_iff_right hj,and_iff_right hh]
  exact ⟨fun z => ⟨by omega,eq.trans z⟩,fun ⟨_,z⟩ => eq.symm.trans z⟩

theorem adjRead (hj : j<31) (hh : h<31) :
    bit (adj a.w a.s j) i h=true ↔ v.adj j h := by
  have eq := transpose p.width (show j<32 by omega) (show h<32 by omega) (rows a.s)
  change bit (revs a.w a.s j) i h=bit (rows a.s h) i j at eq
  rw [adj,orBit,eq,p.rowRead hj hh,p.rowRead hh hj]
  rfl

theorem knownRead (hj : j<32) (hg : g<5) :
    bit (a.L g) i j=true ↔ v.lab j=g+4 := by
  rw [p.enc.labels _ _ (by omega)]
  have l (d : Col) (k : keep d=true) :
      bit (col a.s d) i j=true ↔ test (row d) j :=
    let eq := p.read d k ⟨j,hj⟩
    ⟨fun z => ⟨hj,eq.trans z⟩,fun ⟨_,z⟩ => eq.symm.trans z⟩
  rcases (show g=0 ∨ g=1 ∨ g=2 ∨ g=3 ∨ g=4 by omega) with rfl|rfl|rfl|rfl|rfl
  · exact l .l4 rfl
  · exact l .l5 rfl
  · exact l .l6 rfl
  · exact l .l7 rfl
  · have sm := p.ok.prof.single
    change bit (ones31 a.w*a.t.d8) i j=true ↔ j=0 ∧ a.t.d8=1
    rw [repeatBit p.width hj (by omega)]
    rcases (show a.t.d8=0 ∨ a.t.d8=1 by omega) with q|q
    · simp [q]
    · rw [q,show (1:Nat)=2^0 by rfl,Nat.testBit_two_pow]
      simp [eq_comm]

theorem belong (hg : g<4) :
    lane (count a.w (a.L g)) i < classCount a.t (g+4) ↔ v.free (g+4) := by
  rw [p.enc.quota,popExact p.width]
  have eq : ((List.range 32).filter (bit (a.L g) i ·)).length =
      ((List.range v.n).filter (fun j => v.lab j == g+4)).length := by
    apply List.Perm.length_eq
    apply (List.perm_ext_iff_of_nodup (List.nodup_range.filter _) (List.nodup_range.filter _)).mpr
    intro m
    simp only [List.mem_filter,List.mem_range,beq_iff_eq]
    constructor
    · rintro ⟨lo,pay⟩
      have h := (p.knownRead lo (by omega : g<5)).mp pay
      exact ⟨p.proper.occ _ (by omega),h⟩
    · rintro ⟨lt,h⟩
      have lo : m<32 := by have := p.proper.real.size;omega
      exact ⟨lo,(p.knownRead lo (by omega)).mpr h⟩
  rw [eq]
end Reads
end
end T31.Search.Packed.Star
