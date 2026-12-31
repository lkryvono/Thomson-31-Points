module
public import T31.RawBill

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane.Fix
open Cert T31.Face
noncomputable section

open Set Form Block
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
def cell (q : B4.Pack) (a : ℕ) := Icc (lowerAt q a) (upperAt q a)
def SideGeo (q : B4.Pack) (g : Row) (a b c : ℕ) :=
   ∀ r ∈ cell q a, ∀ u ∈ cell q b, ∀ v ∈ cell q c, Geom q.r.d g (lowerAt q a) (upperAt q a) r u v
structure VerifiedBox (q : B4.Pack) (g : SGrid) (r a b c : ℕ) : Prop where
  x : Slice g.a r 0 = a
  y : Slice g.b r 0 = b
  z : Slice g.c r 0 = c
  X : SideGeo q (Slice g.a r) a b c
  Y : SideGeo q (Slice g.b r) b c a
  Z : SideGeo q (Slice g.c r) c a b

def Spikes (q : B4.Pack) (n : ℕ) (f : Cert.Face) :=
   ∀ i, i<3 → Spiked q.r.d f.ep (dir q.r.d n i) i
variable {q : B4.Pack} {n i j l h v z m r a b c : ℕ} {hint : ℕ → ℕ} {f : Cert.Face} {x : B4.Extra}

theorem bill_cyclic (q : B4.Pack) (n : ℕ) (u v : ℝ) :
    (fun s => billP q.r.d n v s u) = billLine (fees q.r.d (dir q.r.d n 1))
      (fees q.r.d (dir q.r.d n 2) u) (fees q.r.d (dir q.r.d n 0) v)
      (weight q.r.d n 1) (weight q.r.d n 2) (weight q.r.d n 0) u v ∧
    (fun s => billP q.r.d n u v s) = billLine (fees q.r.d (dir q.r.d n 2))
      (fees q.r.d (dir q.r.d n 0) u) (fees q.r.d (dir q.r.d n 1) v)
      (weight q.r.d n 2) (weight q.r.d n 0) (weight q.r.d n 1) u v := by
  constructor <;> funext s <;> unfold billP billLine Form.bill <;> ring

theorem Running.row (u : Running q n f x hint) (D : Spikes q n f)
    (t : VerifiedBox q x.g r a b c) :
    BoundsOnG (billP q.r.d n) (lows q a b c) (highs q a b c) q.r.d n r x.g f.cp f.ep := by
  intro p v w e g j
  obtain ⟨p0,w0,A,rfl⟩ := u.obtain_rowG (by decide : 0<3) e
  obtain ⟨p1,w1,B,rfl⟩ := u.obtain_rowG (by decide : 1<3) g
  obtain ⟨p2,w2,C,rfl⟩ := u.obtain_rowG (by decide : 2<3) j
  rw [t.x] at A
  rw [t.y] at B
  rw [t.z] at C
  constructor
  · intro s hs y hy
    exact A.bound (i:=weight q.r.d n 0) (j:=weight q.r.d n 1) (l:=weight q.r.d n 2)
      (m:=mean q.r.d n) (g:=Slice x.g.b r) (h:=Slice x.g.c r) u.hk u.sn B C hs hy
      (fun r hr => t.X r hr _ hs _ hy) (D 0 (by decide))
  · intro s hs y hy
    rw [(bill_cyclic q n s y).1]
    exact B.bound (m:=mean q.r.d n) (g:=Slice x.g.c r) (h:=Slice x.g.a r) u.hk u.sn C A hs hy
      (fun r hr => t.Y r hr _ hs _ hy) (D 1 (by decide))
  intro s hs y hy
  rw [(bill_cyclic q n s y).2]
  exact C.bound (m:=mean q.r.d n) (g:=Slice x.g.a r) (h:=Slice x.g.b r) u.hk u.sn A B hs hy
    (fun r hr => t.Z r hr _ hs _ hy) (D 2 (by decide))

end
end T31.One.Lane.Fix
