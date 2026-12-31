module
public import T31.Gram16
public import T31.Box16
public import T31.Loss

@[expose] public section
set_option maxRecDepth 8192
namespace T31.Fix
open Speed
open Face (Branch)
noncomputable section

structure Mark where
  code : ℕ
  ok : Bool
def Low (x : Mark) (a : ℝ) := x.ok = true → v x.code ≤ a
def lit (n : ℕ) : Mark := ⟨n,true⟩
def Mark.sum (x y : Mark) := mk (plus x.code y.code)
  (x.ok && y.ok && Nat.blt 0 (plus x.code y.code))
def scaleDown (x : ℕ) (y : J) : Mark := ⟨lower x y.i.h,
  y.ok && Nat.ble x C && Nat.blt 0 (raw x y.i.h)⟩
def bot (x y : J) := if Nat.blt x.i.l C then y.i.l else y.i.h
def quotDown (x y : J) : Mark :=
  let q := ratio x.i.l (Nat.sub (bot x y) C)
  ⟨q,x.ok && y.ok && Nat.blt C y.i.l && Nat.blt 0 q⟩

variable {a b d : ℝ} {x y : J} {p q : Mark} {n : ℕ}
theorem Low.add (hp : Low p a) (hq : Low q b) : Low (p.sum q) (a+b) := by
  intro o
  simp only [Mark.sum,Bool.and_eq_true,Nat.blt_eq] at o ⊢
  exact (plus_lo (a:=p.code) (b:=q.code) o.2).trans_le (add_le_add (hp o.1.1) (hq o.1.2))

theorem Low.scale (h : v n ≤ d) (hy : Mem y b) (hb : 0 ≤ b) :
    Low (scaleDown n y) (d*b) := by
  intro o
  simp only [scaleDown,Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq] at o
  exact (prod_lo o.2).trans ((mul_le_mul_of_nonpos_left (hy o.1.1).2 (nonpos o.1.2)).trans
    (mul_le_mul_of_nonneg_right h hb))

theorem Mem.quot (hx : Mem x a) (hy : Mem y b) : Low (quotDown x y) (a/b) := by
  intro o
  simp only [quotDown,Bool.and_eq_true,Nat.blt_eq] at o
  obtain ⟨⟨⟨i,j⟩,k⟩,h⟩ := o
  obtain ⟨l,u⟩ := hy j
  have t := (positive k).trans_le l
  have g : C < y.i.h := by
    by_contra! e
    exact (t.trans_le u).not_ge (nonpos e)
  have f : C < bot x y := by unfold bot; split <;> assumption
  have z := ratio_lo (a:=x.i.l) (b:=bot x y - C) (Nat.sub_pos_of_lt f) h
  rw [w_eq f.le] at z
  apply z.trans
  apply le_trans _ (div_le_div_of_nonneg_right (hx i).1 t.le)
  unfold bot
  simp only [Nat.blt_eq]
  rw [div_eq_mul_inv,div_eq_mul_inv]
  split
  · exact mul_le_mul_of_nonpos_left (inv_anti₀ (positive k) l) (nonpos (by omega))
  · exact mul_le_mul_of_nonneg_left (inv_anti₀ t u) (nonneg (by omega))

def part (n : ℕ) (a b c : Side) : Mark :=
  let s := b.u.a c.u
  let m := (input (iv n 4)).m (a.u.s s)
  ((lit (at64 n 1)).sum (scaleDown (at64 n 2) s)).sum (quotDown m (b.r.pp c.r))

theorem part_code (n : ℕ) (a b c : Side) :
    (part n a b c).code = F.fpart n a.raw b.raw c.raw := by
  simp only [part,Mark.sum,lit,scaleDown,quotDown,bot,F.fpart,Side.raw,J.a,J.pp,J.s,J.m,input]
  congr 3

structure Node (n : ℕ) (i : Branch) (r : ℝ) : Prop where
  coord : v (at64 n 0) = r
  φ : v (at64 n 1) ≤ i.φ.v r
  β : v (at64 n 2) ≤ i.β.v r
  μ : Fits (iv n 4) (i.μ.v r)
def corner (n : ℕ) := side (exactI (at64 n 0))

variable {i j k : Branch} {r s t : ℝ} {l m : ℕ}
theorem Node.good (h : Node n i r) : Good (corner n) r := by
  rw [← h.coord]
  exact (exact_mem _).side

theorem Node.part (x : Node n i r) (y : Node l j s) (z : Node m k t) :
    Low (Fix.part n (corner n) (corner l) (corner m)) (i.raw r s t) := by
  have h : Low (lit (at64 n 1)) (i.φ.v r) := fun _ => x.φ
  have f : Mem (input (iv n 4)) (i.μ.v r) := fun _ => x.μ
  have g := y.good.len.add z.good.len
  rw [Branch.raw,sub_sub]
  exact (h.add (Low.scale x.β g (by positivity))).add
    ((f.mul (x.good.len.s g)).quot (y.good.rmem.pp z.good.rmem))
end
end T31.Fix
