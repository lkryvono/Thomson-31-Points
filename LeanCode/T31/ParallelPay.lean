module
public import T31.ValidBill

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane.Block
open Cert Finset
noncomputable section

structure Enough (cp : CP) (g : SGrid) : Prop where
  ones : g.o = rep 128 cp.nl
  a : Columns cp.nl g.a
  b : Columns cp.nl g.b
  c : Columns cp.nl g.c

def mean (d : Data) (n : ℕ) := (weight d n 0 + weight d n 1 + weight d n 2)/3
def Three (cp : CP) (g : SGrid) (ep : EP) (k : ℕ) :=
  sum4 (rep 128 cp.nl) g.a ep 0 k + sum4 (rep 128 cp.nl) g.b ep 1 k + sum4 (rep 128 cp.nl) g.c ep 2 k
def ThreeSlots (cp : CP) (g : SGrid) (ep : EP) (p : TP) (d : Data) (n hdr : ℕ) (a b c : Slots) :=
  let o := rep 128 cp.nl
  let i := weight d n 0
  let j := weight d n 1
  let k := weight d n 2
  let m := mean d n
  valid4 p cp hdr (a.used &&& (b.used &&& c.used))
    (axis4 o g.a m i j k a b c) (axis4 o g.b m j k i b c a)
    (axis4 o g.c m k i j c a b) (Three cp g ep (d.k-1)) = true

def Verified (cp : CP) (g : SGrid) (ep : EP) (p : TP) (d : Data) (n hdr : ℕ) :=
  ∃ (a b c : Slots) (u v w : Tests) (A B C : Matrix),
    Compiled g.a g.c g.b cp ep 0 a u A ∧ Compiled g.b g.a g.c cp ep 1 b v B ∧
    Compiled g.c g.b g.a cp ep 2 c w C ∧ ThreeSlots cp g ep p d n hdr a b c

variable {cp : CP} {g : SGrid} {ep : EP} {p : TP} {d : Data} {n hdr : ℕ}
theorem aggs_paid (ok : parallel4 d n p cp ep hdr g = true) (u : Enough cp g)
    (s : ∀ j, j<cp.ns → Small6 (proj ep j)) : Verified cp g ep p d n hdr := by
  unfold parallel4 at ok
  have b := (Bool.and_eq_true_iff.mp ok).2
  rw [show bindN = (fun x f => f x) from funext (fun x => funext (bind_eq x)),u.ones] at b
  obtain ⟨x,l,A,xs,b⟩ := aggregated u.a u.c u.b s b
  obtain ⟨y,m,B,ys,b⟩ := aggregated u.b u.a u.c s b
  obtain ⟨z,k,C,zs,b⟩ := aggregated u.c u.b u.a s b
  exact ⟨x,y,z,l,m,k,A,B,C,xs,ys,zs,b⟩

theorem hweight (d : Data) (n i : ℕ) : weight d n i < 2^56 :=
  lt_trans (show weight d n i < 2^40 from get_lt ..) (by decide)

theorem hmean (d : Data) (n : ℕ) : mean d n < 2^56 := by
  have := hweight d n 0
  have := hweight d n 1
  have := hweight d n 2
  unfold mean
  omega

end
end T31.One.Lane.Block
