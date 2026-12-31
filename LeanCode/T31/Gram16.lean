module
public import T31.Core.Mixed
public import T31.Root4

@[expose] public section
namespace T31.Fix
open Speed Face
noncomputable section

structure Side where
  r : J
  u : J
  t : J
  w : J

def side (r : J) : Side :=
  let u := r.pp r
  let t := oneI.s u.half
  ⟨r,u,t,oneI.s (t.pp t)⟩
def dot (a b c : Side) := a.t.s (b.t.pp c.t)
def gram (a b c : Side) := (b.w.pp c.w).s (dot a b c).sq
def grams (a b c : Side) := ((gram a b c).cut (gram b a c)).cut (gram c a b)
def Side.raw (a : Side) : Speed.Side := ⟨a.r.i,a.u.i,a.t.i,a.w.i⟩

theorem side_raw (x : J) : (side x).raw = Speed.side x.i := rfl
theorem grams_raw (a b c : Side) : (grams a b c).i = Speed.grams a.raw b.raw c.raw := rfl

structure Good (a : Side) (r : ℝ) : Prop where
  rmem : Mem a.r r
  len : Mem a.u (r^2)
  prod : Mem a.t (Jet.dot.v r)
  perp : Mem a.w (1-(Jet.dot.v r)^2)

variable {a b c : Side} {r s t : ℝ}
theorem Mem.side {x : J} (h : Mem x r) : Good (Fix.side x) r := by
  have p := h.pp h
  rw [← pow_two] at p
  have q : Mem (oneI.s (x.pp x).half) (Jet.dot.v r) := one_mem.s p.half
  have u := q.pp q
  rw [← pow_two] at u
  exact ⟨h,p,q,one_mem.s u⟩

theorem Good.dot (x : Good a r) (y : Good b s) (z : Good c t) :
    Mem (Fix.dot a b c) (Jet.dot.v r-Jet.dot.v s*Jet.dot.v t) :=
  x.prod.s (y.prod.pp z.prod)
theorem Good.gram (x : Good a r) (y : Good b s) (z : Good c t) :
    Mem (Fix.gram a b c) (Δ (Jet.dot.v r) (Jet.dot.v s) (Jet.dot.v t)) := by
  rw [Δ_eq]
  exact (y.perp.pp z.perp).s (x.dot y z).sq
theorem Good.grams (x : Good a r) (y : Good b s) (z : Good c t) :
    Mem (Fix.grams a b c) (Δ (Jet.dot.v r) (Jet.dot.v s) (Jet.dot.v t)) := by
  have h := y.gram x z
  have k := z.gram x y
  rw [Δ_swap, Δ_rot] at h
  rw [← Δ_rot] at k
  exact ((x.gram y z).cut h).cut k

theorem roots_sound {g : J} {l u : ℕ} (h : Mem g r)
    (ok : g.ok = true) (check : roots g.i l u = true) :
    0 < r ∧ w l ≤ Real.sqrt r ∧ Real.sqrt r ≤ w (u+1) := by
  simp only [roots,isRoot,Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq] at check
  obtain ⟨⟨⟨lo,_⟩,ll,_⟩,_,hh⟩ := check
  obtain ⟨a,b⟩ := h ok
  have hp := (positive lo).trans_le a
  unfold v at a b
  rw [← castS] at a b
  have t := T31.One.floor_root (S:=S) (C:=C) (x:=r) (l:=l) (u:=u)
    (a:=g.i.l) (b:=g.i.h) (by decide) lo.le ll hh a b
  unfold w
  rw [Nat.cast_add,Nat.cast_one,← castS]
  exact ⟨hp,t.2⟩

end
end T31.Fix
