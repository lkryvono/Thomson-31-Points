module
public import T31.R6.Market

@[expose] public section
namespace T31.Wide
open CAP Rims
set_option maxHeartbeats 800000
def all5 (f : ℕ → Bool) := f 0 && f 1 && f 2 && f 3 && f 4

theorem all5_get {f : ℕ → Bool} (h : all5 f = true) {i : ℕ} (hi : i<5) : f i = true := by
  simp only [all5,Bool.and_eq_true] at h
  interval_cases i <;> tauto

namespace Book
variable (B : Book)
def allowed (a b c x y w : ℕ) :=
  Nat.blt 0 (a+b) && Nat.blt 0 (b+c) && Nat.blt 0 (c+a) && Nat.blt 0 (b+x) &&
  Nat.blt 0 (c+x) && Nat.blt 0 (c+y) && Nat.blt 0 (a+y) && Nat.blt 0 (a+w) &&
  Nat.blt 0 (b+w) && Nat.ble (mark a+mark b+mark c+mark x+mark y+mark w) B.cap

def zpass (a b c x y w : ℕ) :=
  if B.allowed a b c x y w then Nat.ble
    (Nat.add (Nat.add (B.zv a w b c y) (B.zv b x c a w)) (B.zv c y a b x)) 3298534883328
  else true
def zcheck := all5 fun a => all5 fun b => all5 fun c =>
  all5 fun x => all5 fun y => all5 fun w => B.zpass a b c x y w

def high (a l v : ℕ) := all5 fun b => all5 fun c =>
  if Nat.ble (mark a + mark b + mark c) B.cap then Nat.ble v (B.cv l b c) else true
def angles (d l : ℕ) : Prop :=
  0 ≤ B.W l ∧ 2 * 31415926536 * B.W l ≤ 10000000000 * d * B.Q l

variable {B} {a d l v : ℕ}
theorem theta (ok : B.angles d l) : 2*Real.pi*(B.W l:ℝ) ≤ d * (B.Q l:ℝ) := by
  have pi : 2*Real.pi ≤ 2*3.1415926536 := by linarith [Real.pi_lt_d20]
  have z : 2 * 31415926536 * (B.W l:ℝ) ≤ 10000000000 * d * (B.Q l:ℝ) := by exact_mod_cast ok.2
  have e := mul_le_mul_of_nonneg_right pi (show (0:ℝ) ≤ B.W l by exact_mod_cast ok.1)
  linarith

theorem sec (h : B.zcheck = true) : B.plane.sectors := by
  intro a b c x y w ok
  obtain ⟨⟨ha,hb,hc,hx,hy,hw⟩,⟨ab,bc,ca⟩,⟨bx,cx,cy,ay,aw,bw⟩,rare⟩ := ok
  have e : B.zpass a b c x y w = true :=
    all5_get (all5_get (all5_get (all5_get (all5_get (all5_get h ha) hb) hc) hx) hy) hw
  change _ ≤ B.cap at rare
  have yes : B.allowed a b c x y w = true := by
    simp only [allowed,Bool.and_eq_true,Nat.blt_eq,Nat.ble_eq]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨ab,bc⟩,ca⟩,bx⟩,cx⟩,cy⟩,ay⟩,aw⟩,bw⟩,rare⟩
  rw [zpass,if_pos yes,Nat.ble_eq] at e
  change B.zv a w b c y + B.zv b x c a w + B.zv c y a b x ≤ _ at e
  simp only [plane,half]
  omega

theorem no_sectors (h : B.zb = 0) : B.plane.sectors := by
  intro a b c x y w _
  simp [plane,zv,h]

theorem high_ok {r : Line} (hd : B.db = 0) (hz : B.zb = 0) (hl : l ∈ B.labels a)
    (ht : B.angles d l) (check : B.high a l v = true)
    (inc : r.m ≤ (v:ℤ) - bias + B.Q l) (cost : r.eval a d ≤ d * ((v:ℤ) - bias)) :
    B.plane.High r a d := by
  refine ⟨l,hl,theta ht,(v:ℤ)-bias,inc,cost,?_⟩
  intro w b c y _ hb hc _ rare
  have e : (if Nat.ble (mark a + mark b + mark c) B.cap then Nat.ble v (B.cv l b c) else true) = true :=
    all5_get (all5_get check hb) hc
  change _ ≤ B.cap at rare
  rw [if_pos (Nat.ble_eq.mpr rare),Nat.ble_eq] at e
  simp only [Plane.unitCost,Plane.part,plane,dv,zv,hd,hz]
  simp
  omega
end Book
end T31.Wide
