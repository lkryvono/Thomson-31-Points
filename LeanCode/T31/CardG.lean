module
public import T31.FaceRim
public import T31.Signs
@[expose] public section
noncomputable section
namespace G16.Bridge
open T31 T31.Words T31.Slip T31.Face T31.CaseGeometry T31.Assembly T31.Rims T31.Census
open Production Receipt31 Finset
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 22000
open _root_.Speed
variable {Y : Config} {A : Faceted Y} {i : T31.Label}
private theorem rawEq (x w j : ℕ) : field x w j = x / 2 ^ (w * j) % 2 ^ w := by
  show (x >>> (w*j)) &&& ((1 <<< w)-1) = _
  rw [Nat.one_shiftLeft,Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow]
theorem bottom (w : ℕ) : field w 48 0 = w % 2^48 := by simp only [rawEq,mul_zero,pow_zero,Nat.div_one]
theorem lowCenter (w : ℕ) : Slip.center (field w 48 0) = Slip.center w := by
  rw [bottom];exact Nat.mod_mod_of_dvd _ (show 16 ∣ 2^48 by decide)
theorem lowLetter (w j : ℕ) (h : j < 11) : letter (field w 48 0) j = letter w j := by
  obtain ⟨d,e⟩ : ∃ d : ℕ, 48 = 4*(j+1)+ (4+d) := ⟨48-4*(j+1)-4,by omega⟩
  rw [letter,bottom,letter,rawEq,rawEq,e,pow_add,Nat.mod_mul_right_div_self]
  exact Nat.mod_mod_of_dvd _ (pow_dvd_pow _ (by omega))

structure Card where
  mid : ℕ
  l : ℕ
  bits : ℕ

namespace Card
variable (c : Card)
def n := c.mid+4
def item (h : ℕ) := field c.bits 4 (h % c.n)
def jump (n k : ℕ) (r : Bool) (h : ℕ) :=
  (k+(bif r then n-h%n else h%n))%n
def checkName (name k : ℕ) (r : Bool) :=
  Nat.beq (Slip.center name) c.mid &&
  [false,true].all fun flip =>
    let dir := xor r flip
    let pos := bif flip then c.n-1-k else k
    (List.range c.n).all fun h =>
      let ix := Card.jump c.n pos dir h
      Nat.beq (c.item h) (letter name (bif flip then c.n-1-ix else ix))

structure Has (A : Faceted Y) (i : T31.Label) (v : ℕ → T31.Label) (r : Bool) : Prop where
  tour : Tour A i v r
  wrap : ∀ t, v (t%deg A i) = v t
  mid : c.mid = color A i
  count : c.n = deg A i
  color : ∀ t, c.item t = Census.color A (v t)

variable {c} {x w k : ℕ} {u : ℕ → T31.Label} {r : Bool}
theorem see (a : Actual A) (turns : Tours) (seen : Seen A i x u) (cw : Corresponds x w)
    (ck : c.checkName (field w 48 0) k r = true) :
    ∃ s d, c.Has A i (order u (deg A i) s d) d := by
  obtain ⟨cen,f,h⟩ := cw
  simp only [checkName,Bool.and_eq_true,Nat.beq_eq,lowCenter] at ck
  have mid := ck.1.symm.trans (cen.symm.trans seen.mid)
  have nx := cen.trans ck.1
  have cnt : c.n = deg A i := by rw [n,← nx,seen.num]
  let d := xor r f
  let s := bif f then c.n-1-k else k
  refine ⟨s,d,turns A i u a.ready seen.wheel s d,
    fun j => by simp only [order,Nat.mod_mod],mid,cnt,?_⟩
  intro b
  let t := b%c.n
  have pn : 0 < c.n := Nat.succ_pos _
  have lt : t < c.n := Nat.mod_lt _ pn
  let j := Card.jump c.n s d t
  have jl : j<c.n := Nat.mod_lt _ pn
  have ce : c.item t = letter (field w 48 0) (bif f then c.n-1-j else j) :=
    Nat.beq_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp ck.2 f
      (by cases f <;> simp)) t (List.mem_range.mpr lt))
  have lu : (bif f then c.n-1-j else j)<Slip.center x+4 := by
    rw [nx];change _ < c.n;cases f <;> simp only [cond_true,cond_false] <;> omega
  have lb : (bif f then c.n-1-j else j)<11 := by
    have := a.max i
    rw [seen.num] at lu
    omega
  have ix : (bif f then Slip.center x + 3 - (bif f then c.n-1-j else j)
             else (bif f then c.n-1-j else j)) = j := by
    have y : c.n = Slip.center x+4 := by rw [n,nx]
    cases f <;> simp only [cond_true,cond_false] <;> omega
  have jo : order u (deg A i) s d b = u j := by
    simp only [order,←cnt,j,Card.jump,t,Nat.mod_mod]
  have hv : c.item t = c.item b := by simp only [item,t,Nat.mod_mod]
  rw [jo,← hv,ce,lowLetter _ _ lb,h _ lu,ix,seen.letters _ (by omega)]

end Card
end G16.Bridge
end
