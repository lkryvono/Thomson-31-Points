module
meta import T31Reader
public import T31.InitPass
public import T31.High

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.Search.Packed
noncomputable section

def Unfinished (v : View) (a b l r c h : Nat) :=
  size v c=31 ∨ ∃ j, j<31 ∧ Remains v a b l r c h j

variable {T : Target} {t : Tables31} {d : Edit} {v : View} {i j a b l r c h w x : Nat}

theorem loBits (hi : i<w) (hj : j<32) :
    bit (Words.low w) i j=true ↔ j<31 := by
  rw [bit,Words.low_bit hi hj,decide_eq_true_eq]

theorem lowSmall (w : Nat) : Small w (Words.low w) := by
  apply smallFrom
  intro i hi
  rw [bit,Words.low_bit hi (by decide)]
  rfl

theorem bitNZ (hi : i<w) (hj : j<32) (s : Small w x)
    (blank : ∀ k, k<32 → bit x i k=false) : bit (nz w x) i j=false := by
  rw [testNZ hi hj s,bitZero.mpr blank]
  simp

namespace Visit
variable (f : Visit d i t v T a b l r c h)
include f

theorem sameLow (all : size v c=31) :
    ∀ k, k<32 → bit (d.used ^^^ Words.low d.w) i k=false := by
  intro k hk
  have sm : Small d.w d.used := lowOr (smallUsed (d:=d) f.small) f.smallC
  by_cases q : k<31
  · have u := (f.usedAt q).mpr (by omega)
    have y := (loBits f.hi hk).mpr q
    unfold bit at *
    rw [Nat.testBit_xor,u,y]
    rfl
  · rw [show k=31 by omega,smallBit (lowXor sm (lowSmall _)) f.hi]

theorem noStop (tidy : Tidy d.s) (fin : Finished T v a b l r c h)
    (tail : Unfinished v a b l r c h) (hj : j<31) : bit (d.reject t) i j=false := by
  have j32 : j<32 := by omega
  have openLow : Small d.w d.opened :=
    lowOr ((clearOther (d:=d) tidy).small _)
      (lowAnd (lowOr (lowCut ((clearWh (d:=d) tidy).small _) _) f.smallC) _)
  rw [Edit.reject,Bool.eq_false_iff,Ne,orBit,(f.inputPass fin).clearFinal hj,andBit,flipBit f.hi j32]
  rintro (fail|⟨closed,short⟩)
  · contradiction
  rcases tail with all|⟨k,hk,h⟩
  · have sm : Small d.w d.used := lowOr (smallUsed (d:=d) f.small) f.smallC
    exact Bool.eq_false_iff.mp (bitNZ f.hi j32 (lowXor sm (lowSmall _)) (f.sameLow all)) short
  · have op := (f.toFrame.openExact f.small f.hc f.picked hk).mpr h
    exact Bool.eq_false_iff.mp closed ((nonzeroIff f.hi j32 openLow).mpr ⟨k,by omega,op⟩)

theorem survives (tidy : Tidy d.s) (fin : Finished T v a b l r c h)
    (tail : Unfinished v a b l r c h) : Live (d.live t) i := by
  intro j hj
  have hc := f.hc
  have liveC : bit d.tried i j=true :=
    (nonzeroIff f.hi hj f.smallC).mpr ⟨c,by omega,(f.picked c (by omega)).mpr rfl⟩
  have empty (k : Nat) (hk : k<32) : bit (d.reject t &&& Words.low d.w) i k=false := by
    rw [Bool.eq_false_iff,Ne,andBit,loBits f.hi hk]
    exact fun q => Bool.eq_false_iff.mp (f.noStop tidy fin tail q.2) q.1
  change bit (d.live t) i j=true
  rw [Edit.live,cutBit,Edit.dead,Bool.eq_false_iff,Ne,andBit,
    bitNZ f.hi hj (lowAndR _ (lowSmall _)) empty]
  simp [liveC]

end Visit

theorem deliver {z : State31} {code : Nat}
    (hi : i<d.w) (live : Live (d.live t) i) (e : extra z = extras d t code) :
    Live z.active i ∨ Live z.paid i ∨ Live z.dying i := by
  by_cases fold : bit code i 4=true
  · right; left
    intro j hj
    change bit (extra z).paid i j=true
    rw [e]
    exact (sprayed hi hj code 4).trans fold
  by_cases die : bit code i 5=true
  · right; right
    intro j hj
    change bit (extra z).dying i j=true
    rw [e]
    exact (sprayed hi hj code 5).trans die
  left
  intro j hj
  change bit (extra z).live i j=true
  rw [e]
  change bit (d.cont t code) i j=true
  rw [Edit.cont,cutBit,Bool.eq_false_iff,Ne,orBit,sp,sp,sprayed hi hj,sprayed hi hj]
  exact ⟨live j hj,fun q => q.elim fold die⟩

end
end T31.Search.Packed
