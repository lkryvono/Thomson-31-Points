module
meta import T31Reader
public import T31.StarRead

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option maxRecDepth 20000
namespace T31.Search.Packed.Star
noncomputable section

variable {w x y i j u b k : Nat} {a : Job} {T : Target} {v : View} {row : Row}

theorem bitOne (x : Nat) (hi : i<w) :
    lane (x &&& ones31 w) i = (bit x i 0).toNat := by
  rw [laneAnd,laneOne hi,oneDigit,laneBit _ _ (by decide)]

theorem fragment (x : Nat) (hi : i<w) (hu : u<32) :
    lane ((x &&& ones31 w)*u) i = if bit x i 0 then u else 0 := by
  have sm (j : Nat) (hj : j≤i) : lane (x &&& ones31 w) j*u < 4294967296 := by
    rw [bitOne x (show j<w by omega)]
    cases bit x j 0 <;> simp <;> omega
  rw [laneTimes sm,bitOne x hi]
  cases bit x i 0 <;> simp

theorem digitHit (a : Job) (x : Nat) (hi : i<a.w) (hu : u≤4) (hj : j<32) :
    bit (a.digit x u) i j=true ↔
      ∃ g, g<5 ∧ bit (nz a.w (x &&& a.L g)) i 0=true ∧ (g+u).testBit j=true := by
  rw [Job.digit,aggBit (by decide)]
  apply exists_congr
  intro g
  apply and_congr_right
  intro hg
  rw [←laneBit _ _ hj,Job.o,fragment _ hi (by omega)]
  cases bit (nz a.w (x &&& a.L g)) i 0 <;> simp

theorem digitFits (a : Job) (x : Nat) (hu : u≤4) : FitsWord a.w (a.digit x u) := by
  apply fitAggregate (by decide)
  intro j hj
  apply fitMul (fitRight _ (fitOne _))
  intro i hi
  rw [bitOne _ hi]
  cases bit (nz a.w (x &&& a.L j)) i 0 <;> simp <;> omega

theorem letterLow (a : Job) (hi : i<a.w) (k : Nat) : lane (a.letter k) i<8 := by
  apply smallBitBound (b:=3)
  intro j lo hj
  apply Bool.eq_false_iff.mpr
  rw [Ne,Job.letter,digitHit _ _ hi (by decide) hj]
  rintro ⟨g,hg,_,z⟩
  have m := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show g+1<2^3 by omega)
    (Nat.pow_le_pow_right (by decide) lo))
  exact Bool.false_ne_true (m.symm.trans z)

namespace Reads
variable (p : Reads a i T v row)
include p

theorem labeled (small : Small a.w x) (hk : k<31) (pt : Point x i k) (hg : j<5) :
    bit (nz a.w (x &&& a.L j)) i 0=true ↔ v.lab k=j+4 := by
  rw [nonzeroIff p.width (by decide) (lowAnd small _)]
  constructor
  · rintro ⟨l,hl,b⟩
    rw [andBit,pt _ hl,p.knownRead hl hg] at b
    exact b.1.symm ▸ b.2
  · intro l
    have le : k<32 := by omega
    exact ⟨k,le,(andBit _ _ _ _).mpr ⟨(pt _ le).mpr rfl,(p.knownRead le hg).mpr l⟩⟩

theorem letterValue (small : Small a.w x) (hk : k<31) (pt : Point x i k)
    (hu : u≤4) :
    lane (a.digit x u) i = (if v.lab k=0 then 0 else v.lab k-4+u) := by
  have bounds : v.lab k≠0 → 4≤v.lab k ∧ v.lab k≤8 := by
    intro ne
    rw [p.proper.real.exactLab (p.proper.occ _ ne) ne]
    exact T.degrees _ hk
  apply laneExt (laneLt _ _) (by split <;> omega)
  intro j hj
  rw [laneBit _ _ hj,Bool.eq_iff_iff,digitHit _ _ p.width hu hj]
  constructor
  · rintro ⟨g,hg,b,z⟩
    have m := (p.labeled small hk pt hg).mp b
    rw [if_neg (by omega),show v.lab k-4+u=g+u by omega]
    exact z
  · split
    next => simp
    next h =>
      intro b
      have g : v.lab k-4<5 := by omega
      exact ⟨_,g,(p.labeled small hk pt g).mpr (by omega),b⟩
end Reads
end
end T31.Search.Packed.Star
