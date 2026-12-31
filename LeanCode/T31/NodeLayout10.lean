module
public import T31.NodeZ10
public import T31.NodeInterp10
@[expose] public section
namespace T31.Node
open T31.One Lane Lane.Form Cert T31.Face
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 600

def small19 := Nat.mul Node10.o1 4294967295
def small99 := Nat.mul Node10.o9 4294967295
def shape0 (x : Node10.Side) := checkZ10 x && included9 (Nat.lor x.U x.V) small99
def shape1 (x : Node10.Side) := checkZ10 x && included9 x.U small99 && included9 x.V small19
def shape2 (x : Node10.Side) := checkZ10 x && included9 (Nat.lor x.U x.V) small19

structure Words10 where
  (sc U V Z wu wr : ℕ → ℕ)

noncomputable section
structure Decoded10 (b : Words10) (S U V Z W R : ℕ) : Prop where
  sc : Base10 9 S b.sc
  u : Base10 9 U b.U
  v : Base10 9 V b.V
  z : Base10 9 Z b.Z
  w : Base10 9 W b.wu
  r : Base10 9 R b.wr

structure Placed10 (b : Words10) (x : Node10.Side) (a c d e : ℕ) : Prop where
  sc : Base10 a x.sc b.sc
  u : Base10 c x.U (get (64*c) x.U)
  v : Base10 d x.V (get (64*d) x.V)
  w : Base10 e x.w b.wu
  r : Base10 e x.wr b.wr
  z : ZData x b.Z
  ucast : ∀ i, i<9 → get (64*c) x.U i + (536870912-x.uu) = b.U i
  vcast : ∀ i, i<9 → get (64*d) x.V i + (536870912-x.uv) = b.V i

theorem small99_eq : small99 = rep (64*9) 9 * (2^32-1) := by
  change Node10.o9 * (2^32-1) = _
  rw [o9rep]
theorem small19_eq : small19 = rep (64*1) 9 * (2^32-1) := by
  change Node10.o1 * (2^32-1) = _
  rw [o1rep]

variable {b : Words10} {x : Node10.Side} {S U V Z W R : ℕ}

theorem layout0 (h : Decoded10 b S U V Z W R) (u : Node10.lay0 S U V W R x = true)
    (v : Node10.layZ Z x = true) (t : shape0 x = true) : Placed10 b x 9 9 9 81 := by
  change (Nat.beq x.sc S && Nat.beq (x.U+(536870912-x.uu)*Node10.o9) U &&
    Nat.beq (x.V+(536870912-x.uv)*Node10.o9) V && Nat.beq x.w (Node10.spread W) &&
    Nat.beq x.wr (Node10.spread R)) = true at u
  simp only [Bool.and_eq_true,Nat.beq_eq] at u
  obtain ⟨⟨⟨⟨s,a⟩,c⟩,w⟩,r⟩ := u
  obtain ⟨z,l⟩ := Bool.and_eq_true_iff.mp t
  obtain ⟨m,n⟩ := width_parts (x:=x.U) (y:=x.V) l
  obtain ⟨p,q⟩ := width32 (by decide) small99_eq m
  obtain ⟨f,g⟩ := width32 (by decide) small99_eq n
  rw [p.1,o9rep,h.u.1] at a
  rw [f.1,o9rep,h.v.1] at c
  exact ⟨s.symm ▸ h.sc,p,f,w.symm ▸ spread10 h.w,r.symm ▸ spread10 h.r,layoutZ10 h.z v z,
    eq10 (by decide) q h.u.2 (by omega) a,eq10 (by decide) g h.v.2 (by omega) c⟩

theorem layout1 (h : Decoded10 b S U V Z W R) (u : Node10.lay1 S U V W R x = true)
    (v : Node10.layZ Z x = true) (t : shape1 x = true) : Placed10 b x 1 9 1 9 := by
  change (Nat.beq x.sc (Node10.gather S) && Nat.beq (x.U+(536870912-x.uu)*Node10.o9) U &&
    Nat.beq (x.V+(536870912-x.uv)*Node10.o1) (Node10.gather V) && Nat.beq x.w W &&
    Nat.beq x.wr R) = true at u
  simp only [Bool.and_eq_true,Nat.beq_eq] at u
  obtain ⟨⟨⟨⟨s,a⟩,c⟩,w⟩,r⟩ := u
  simp only [shape1,Bool.and_eq_true] at t
  obtain ⟨⟨z,m⟩,n⟩ := t
  obtain ⟨p,q⟩ := width32 (by decide) small99_eq m
  obtain ⟨f,g⟩ := width32 (by decide) small19_eq n
  rw [p.1,o9rep,h.u.1] at a
  rw [f.1,o1rep,(gather10 h.v).1] at c
  exact ⟨s.symm ▸ gather10 h.sc,p,f,w.symm ▸ h.w,r.symm ▸ h.r,layoutZ10 h.z v z,
    eq10 (by decide) q h.u.2 (by omega) a,eq10 (by decide) g h.v.2 (by omega) c⟩

theorem layout2 (h : Decoded10 b S U V Z W R) (u : Node10.lay2 S U V W R x = true)
    (v : Node10.layZ Z x = true) (t : shape2 x = true) : Placed10 b x 1 1 1 1 := by
  change (Nat.beq x.sc (Node10.gather S) &&
    Nat.beq (x.U+(536870912-x.uu)*Node10.o1) (Node10.gather U) &&
    Nat.beq (x.V+(536870912-x.uv)*Node10.o1) (Node10.gather V) &&
    Nat.beq x.w (Node10.gather W) && Nat.beq x.wr (Node10.gather R)) = true at u
  simp only [Bool.and_eq_true,Nat.beq_eq] at u
  obtain ⟨⟨⟨⟨s,a⟩,c⟩,w⟩,r⟩ := u
  obtain ⟨z,l⟩ := Bool.and_eq_true_iff.mp t
  obtain ⟨m,n⟩ := width_parts (x:=x.U) (y:=x.V) l
  obtain ⟨p,q⟩ := width32 (by decide) small19_eq m
  obtain ⟨f,g⟩ := width32 (by decide) small19_eq n
  rw [p.1,o1rep,(gather10 h.u).1] at a
  rw [f.1,o1rep,(gather10 h.v).1] at c
  exact ⟨s.symm ▸ gather10 h.sc,p,f,w.symm ▸ gather10 h.w,r.symm ▸ gather10 h.r,layoutZ10 h.z v z,
    eq10 (by decide) q h.u.2 (by omega) a,eq10 (by decide) g h.v.2 (by omega) c⟩

end
end T31.Node
