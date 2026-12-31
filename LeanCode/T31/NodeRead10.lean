module
public import T31.NodeGet10
public import T31.NodeCaps10
public import T31.NodePerm10
public import T31.NodeEncode10
@[expose] public section
namespace T31.Node.Record
open T31.One Lane Lane.Form Cert T31.Face Node10
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option exponentiation.threshold 620

structure Bounded (r n p q : ℕ) : Prop where
  clip : off r n ≤ p
  low : ∀ i, i<9 → off r n ≤ val r n i
  width : ∀ i, i<9 → delta r n i ≤ q

structure Limits (r : ℕ) (a : Way) : Prop where
  sc : ∀ i, i<9 → val r a.s i ≤ 4*2^56
  w : ∀ i, i<9 → val r 6 i ≤ 2*2^28
  wr : ∀ i, i<9 → val r 7 i ≤ 2*2^28
  U : Bounded r a.u 536870912 (4*2^28)
  V : Bounded r a.v 536870912 (4*2^28)
  Z : Bounded r a.z 268435456 (2*2^28)
  zx : step r a.z ≤ 2*2^28
  up : ∀ i, i<8 → val r a.z (i+1) ≤ val r a.z i + step r a.z
  dn : ∀ i, i<8 → val r a.z i ≤ val r a.z (i+1) + step r a.z

variable {r n j k i s c d e : ℕ} {a : Way} {x : Side}
variable {F : Fees ℝ} {σ κ p y : ℝ}

theorem Bounded.less (h : Bounded r n j k) (t : k < 2^32) : Less r n j :=
  ⟨h.clip,h.low,fun i hi => (h.width i hi).trans_lt t⟩
theorem Limits.valid (h : Limits r a) : RecordOK r a :=
  ⟨fun i hi => (h.sc i hi).trans_lt (by decide),fun i hi => (h.w i hi).trans_lt (by decide),
   fun i hi => (h.wr i hi).trans_lt (by decide),h.U.less (by decide),h.V.less (by decide),
   h.Z.less (by decide),h.zx.trans_lt (by decide),h.up,h.dn⟩

def digs (b : Words10) (x : Side) (c d : ℕ) : DigSide :=
  ⟨b.sc,get (64*c) x.U,get (64*d) x.V,b.wu,b.wr⟩

theorem encoded {b : Words10} (h : Placed10 b x s c d e) :
    EncSide x s c d e (digs b x c d) := ⟨h.sc.1,h.u.1,h.v.1,h.w.1,h.r.1⟩

theorem capped (H : Limits r a) (h : Placed10 (rawWords r a) x s c d e)
    (u : x.uu=536870912-off r a.u) (v : x.uv=536870912-off r a.v)
    (z : x.uz=268435456-off r a.z) (t : x.zx=step r a.z) :
    SideCap10 x (digs (rawWords r a) x c d) := by
  refine ⟨H.sc,?_,?_,?_,H.w,H.wr,h.z.uu,h.z.uv,h.z.uz,t.symm ▸ H.zx⟩
  · intro j hj
    have q := h.ucast j hj
    rw [u,Nat.sub_sub_self H.U.clip] at q
    change get (64*c) x.U j ≤ _
    have b := H.U.width j hj
    unfold delta at b
    change _ = val r a.u j at q
    omega
  · intro j hj
    have q := h.vcast j hj
    rw [v,Nat.sub_sub_self H.V.clip] at q
    change get (64*d) x.V j ≤ _
    have b := H.V.width j hj
    unfold delta at b
    change _ = val r a.v j at q
    omega
  · intro j hj
    have q := h.z.val j hj
    rw [z,Nat.sub_sub_self H.Z.clip] at q
    have b := H.Z.width j hj
    unfold delta at b
    change _ = val r a.z j at q
    omega

structure Decodes (r : ℕ) (a : Way) (x : Side) (s c d e : ℕ) : Prop where
  place : Placed10 (rawWords r a) x s c d e
  digits : EncSide x s c d e (digs (rawWords r a) x c d)
  caps : SideCap10 x (digs (rawWords r a) x c d)

theorem read0 (h : Limits r a) : Decodes r a (Node10.get0 r a) 9 9 9 81 :=
  let v := get0_ok h.valid
  ⟨v,encoded v,capped h v rfl rfl rfl rfl⟩
theorem read1 (h : Limits r a) : Decodes r a (Node10.get1 r a) 1 9 1 9 :=
  let v := get1_ok h.valid
  ⟨v,encoded v,capped h v rfl rfl rfl rfl⟩
theorem read2 (h : Limits r a) : Decodes r a (Node10.get2 r a) 1 1 1 1 :=
  let v := get2_ok h.valid
  ⟨v,encoded v,capped h v rfl rfl rfl rfl⟩

theorem Decodes.read (h : Decodes r a x s c d e)
    (v : ((rawWords r a).part σ κ).Valid F i p y) (hi : i<8)
    (hp : p ∈ I01) (w : 0 ≤ 2*F.halfW) (k : κ ≤ y^2) :
    ((digs (rawWords r a) x c d).read x σ κ).Valid F i p y :=
  placed10 h.place v hi hp w k

theorem Decodes.readA (h : Decodes r a x s c d e)
    (v : ((rawWords r a).part σ κ).Valid F i p y) (hi : i<8)
    (hp : p ∈ I01) (w : 0 ≤ 2*F.halfW) (k : κ ≤ y^2)
    (A : F.u = 0) (B : F.v = 0) (C : F.z = 0) :
    ((digs (rawWords r a) x c d).readA σ κ).Valid F i p y := by
  have b := h.read v hi hp w k
  refine ⟨b.S,?_,?_,?_,?_,?_,?_,w,b.W,b.wr0,b.wr,le_rfl,le_rfl,le_rfl,?_⟩ <;>
    simp [DigSide.readA,mean1,lerp,A,B,C]
end
end T31.Node.Record
