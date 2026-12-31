module
public import T31.Rail11
public import T31.NodeHintProof10
@[expose] public section
noncomputable section
namespace T31.Node.Red
open T31.One Lane Lane.Fix Cert T31.Face Est Record Node10
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
theorem geo_swap {d e : Data} (kn : d.kn=e.kn) (k : d.k=e.k) : GeoSpec10 d = GeoSpec10 e := by
  funext r g o z
  simp only [GeoSpec10,AxisBits,κ10,at9,axis,pos,geometry,kn,k]
theorem extra_swap {d e : Data} {r : Addr} {o n ht : ℕ} (kn : d.kn=e.kn) (k : d.k=e.k)
    (h : extra10 d r o n ht) : extra10 e r o n ht := by
  unfold extra10 at *
  have eq : CheckHeight d r (65536*ht) = CheckHeight e r (65536*ht) := by
    funext i j z
    simp only [CheckHeight,at9,axis,pos,geometry,kn,k]
  rwa [←eq]
structure Meter (d : Data) where
  addr : Addr
  ok : ℕ
  height : ℕ
  valid : extra10 d addr ok 1 height
inductive Tip (d : Data) where
  | nil
  | node (n : ℕ) (meter : Option (Meter d)) (u0 u1 u2 u3 u4 u5 u6 u7 : Tip d)
variable {d : Data}
def checkSlot (r : Addr) (o n : ℕ) : Option (Meter d) → Bool
  | .none => Nat.beq n 0
  | .some e => Nat.beq e.addr.l r.l && Nat.beq e.addr.x r.x && Nat.beq e.addr.y r.y &&
    Nat.beq e.addr.z r.z && Nat.beq e.ok o
def amount : Option (Meter d) → ℕ
  | .none => 0
  | .some e => e.height
theorem slot_ok {r : Addr} {o n : ℕ} {u : Option (Meter d)} (h : checkSlot r o n u = true) :
    extra10 d r o n (amount u) := by
  cases u with
  | none => exact Or.inl (Nat.eq_of_beq_eq_true h)
  | some e =>
    simp only [checkSlot,Bool.and_eq_true,Nat.beq_eq] at h
    obtain ⟨⟨⟨⟨l,x⟩,y⟩,z⟩,o⟩ := h
    have hr : e.addr = r := by
      change Addr.mk e.addr.l e.addr.x e.addr.y e.addr.z = _
      rw [l,x,y,z]
    rw [←o,←hr]
    exact Or.inr (e.valid.resolve_left (by decide))
def Tip.hint (u : Tip d) : Hint10 :=
  Tip.rec (motive:=fun _ => Hint10) .nil (fun n m _ _ _ _ _ _ _ _ => .node n (amount m)) u
def Tip.check (u : Tip d) : Addr → Tree3 → Bool :=
  Tip.rec (motive:=fun _ => Addr → Tree3 → Bool) (fun _ _ => true)
    (fun n m _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 h6 h7 r t =>
      Tree3.rec (motive:=fun _ => Bool) true
        (fun _ ok _ c0 c1 c2 c3 c4 c5 c6 c7 _ _ _ _ _ _ _ _ =>
          checkSlot r ok n m && h0 (r.sub 0 0 0) c0 && h1 (r.sub 0 0 1) c1 &&
          h2 (r.sub 0 1 0) c2 && h3 (r.sub 0 1 1) c3 &&
          h4 (r.sub 1 0 0) c4 && h5 (r.sub 1 0 1) c5 &&
          h6 (r.sub 1 1 0) c6 && h7 (r.sub 1 1 1) c7) t) u
theorem hint_ok {r : Addr} {u : Tip d} {t : Tree3} (h : Checked3 (GeoSpec10 d) r t)
    (a : u.check r t = true) : VerifiedHint d r u.hint t := by
  induction u generalizing t r with
  | nil => exact .plain h
  | node n m v0 v1 v2 v3 v4 v5 v6 v7 i0 i1 i2 i3 i4 i5 i6 i7 =>
    cases h with
    | none => exact .missing ..
    | @entry r g ok z c0 c1 c2 c3 c4 c5 c6 c7 w a0 a1 a2 a3 a4 a5 a6 a7 =>
      change (checkSlot r ok n m && v0.check (r.sub 0 0 0) c0 && v1.check (r.sub 0 0 1) c1 &&
          v2.check (r.sub 0 1 0) c2 && v3.check (r.sub 0 1 1) c3 &&
          v4.check (r.sub 1 0 0) c4 && v5.check (r.sub 1 0 1) c5 &&
          v6.check (r.sub 1 1 0) c6 && v7.check (r.sub 1 1 1) c7) = true at a
      simp only [Bool.and_eq_true] at a
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨slot,b0⟩,b1⟩,b2⟩,b3⟩,b4⟩,b5⟩,b6⟩,b7⟩ := a
      exact .branch w (slot_ok slot) (i0 a0 b0) (i1 a1 b1) (i2 a2 b2) (i3 a3 b3)
        (i4 a4 b4) (i5 a5 b5) (i6 a6 b6) (i7 a7 b7)
end T31.Node.Red
end
