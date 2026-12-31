module
public import T31.NodeExpand10
@[expose] public section
namespace T31.Node.Record
open T31.One Lane Finset Cert Node10
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 620

def off (r n : ℕ) := wrd r (70+n)
def step (r n : ℕ) := wrd r (72+n)
def val (r n : ℕ) := get 64 (fld r n)
def rawWords (r : ℕ) (a : Way) : Words10 :=
  ⟨val r a.s,val r a.u,val r a.v,val r a.z,val r 6,val r 7⟩
def delta (r n i : ℕ) := val r n i - off r n

variable {r n s c y : ℕ} {a : Way}

theorem fld10 (r n : ℕ) : Base10 1 (fld r n) (val r n) := by
  have t : Tight 64 9 (fld r n) := by
    unfold Tight
    rw [← pow_mul]
    exact Nat.mod_lt _ (by decide : 0 < 2^(64*9))
  exact ⟨(pack_get t).symm,fun _ _ => get_lt ..⟩

theorem wrd10 (x i : ℕ) : wrd x i = get 64 x i := by
  change (x >>> (64*i)) % (2^64) = (x >>> (64*i)) &&& (2^64-1)
  exact (Nat.and_two_pow_sub_one_eq_mod ..).symm

structure Less (r n c : ℕ) : Prop where
  clip : off r n ≤ c
  low : ∀ i, i<9 → off r n ≤ val r n i
  width : Fits 32 9 (delta r n)

theorem Less.base (h : Less r n c) : Base10 1 (su r n) (delta r n) := by
  change fld r n - off r n * o1 = pack 64 9 (delta r n) ∧ _
  rw [(fld10 r n).1,mul_comm (off r n),o1rep,rep_mul (by decide),pack_sub h.low]
  exact ⟨rfl,fits_to h.width (by decide)⟩

theorem Less.big (h : Less r n c) : Base10 9 (s9 (su r n)) (delta r n) :=
  s9_ok h.base (fits_to h.width (by decide))

theorem Less.words (h : Less r n c) (hs : 0<s) (e : Base10 s y (delta r n)) :
    Base10 s y (get (64*s) y) ∧
    ∀ i, i<9 → get (64*s) y i + (c-(c-off r n)) = val r n i := by
  have ve : ∀ i, i<9 → get (64*s) y i = delta r n i := by
    intro i hi
    rw [e.1,get_pack (fits_to e.2 (by omega)) i hi]
  refine ⟨⟨e.1.trans (pack_eq fun i hi => (ve i hi).symm),fun i hi => ?_⟩,?_⟩
  · rw [ve i hi]
    exact e.2 i hi
  intro i hi
  rw [ve i hi,Nat.sub_sub_self h.clip,delta,Nat.sub_add_cancel (h.low i hi)]

structure RecordOK (r : ℕ) (a : Way) : Prop where
  sc : Fits 63 9 (val r a.s)
  w : Fits 63 9 (val r 6)
  wr : Fits 63 9 (val r 7)
  U : Less r a.u 536870912
  V : Less r a.v 536870912
  Z : Less r a.z 268435456
  zx : step r a.z < 2^32
  up : ∀ i, i<8 → val r a.z (i+1) ≤ val r a.z i + step r a.z
  dn : ∀ i, i<8 → val r a.z i ≤ val r a.z (i+1) + step r a.z

private theorem word_mk (r : ℕ) (a : Way) (S U V W R Z : ℕ) (i : ℕ) (hi : i<9) :
    zWord (Node10.mk r a S U V W R Z) i = wrd Z i := by
  interval_cases i <;> rfl

private theorem toZ {z : Node10.Side} {b : ℕ → ℕ} (u : z.uu ≤ 536870912) (v : z.uv ≤ 536870912)
    (w : z.uz ≤ 268435456) (s : Fits 32 9 (zWord z)) (t : z.zx < 2^32)
    (h : ∀ i, i<9 → zWord z i + (268435456-z.uz) = b i)
    (k : ∀ i, i<8 → b (i+1) ≤ b i + z.zx) (l : ∀ i, i<8 → b i ≤ b (i+1) + z.zx) :
    ZData z b := by
  refine ⟨u,v,w,s,t,h,?_,?_⟩
  · intro i hi
    have := k i hi
    have := h i (by omega)
    have := h (i+1) (by omega)
    omega
  · intro i hi
    have := l i hi
    have := h i (by omega)
    have := h (i+1) (by omega)
    omega

theorem z_mk (h : RecordOK r a) (S U V W R : ℕ) :
    ZData (Node10.mk r a S U V W R (su r a.z)) (val r a.z) := by
  let z := Node10.mk r a S U V W R (su r a.z)
  have f : ∀ i, i<9 → zWord z i = delta r a.z i := by
    intro i hi
    refine Eq.trans (b:=wrd (su r a.z) i) ?_ ?_
    · exact word_mk _ _ _ _ _ _ _ _ _ hi
    rw [wrd10,h.Z.base.1,get_pack h.Z.base.2 i hi]
  have fi (i : ℕ) (hi : i<9) : zWord z i + (268435456-z.uz) = val r a.z i := by
    rw [f i hi]
    change delta r a.z i + (268435456-(268435456-off r a.z)) = _
    rw [Nat.sub_sub_self h.Z.clip,delta,Nat.sub_add_cancel (h.Z.low i hi)]
  refine toZ (z:=z) (Nat.sub_le ..) (Nat.sub_le ..) (Nat.sub_le ..) ?_ h.zx fi h.up h.dn
  intro i hi
  rw [f i hi];exact h.Z.width i hi

theorem get0_ok (h : RecordOK r a) : Placed10 (rawWords r a) (Node10.get0 r a) 9 9 9 81 := by
  have U := h.U.words (by decide) h.U.big
  have V := h.V.words (by decide) h.V.big
  exact ⟨s9_ok (fld10 ..) h.sc,U.1,V.1,s81_ok (fld10 ..) h.w,s81_ok (fld10 ..) h.wr,
    z_mk h _ _ _ _ _,U.2,V.2⟩

theorem get1_ok (h : RecordOK r a) : Placed10 (rawWords r a) (Node10.get1 r a) 1 9 1 9 := by
  have U := h.U.words (by decide) h.U.big
  have V := h.V.words (by decide) h.V.base
  exact ⟨fld10 ..,U.1,V.1,s9_ok (fld10 ..) h.w,s9_ok (fld10 ..) h.wr,
    z_mk h _ _ _ _ _,U.2,V.2⟩

theorem get2_ok (h : RecordOK r a) : Placed10 (rawWords r a) (Node10.get2 r a) 1 1 1 1 := by
  have U := h.U.words (by decide) h.U.base
  have V := h.V.words (by decide) h.V.base
  exact ⟨fld10 ..,U.1,V.1,fld10 ..,fld10 ..,z_mk h _ _ _ _ _,U.2,V.2⟩
end
end T31.Node.Record
