module
public import T31.Linked16

@[expose] public section
set_option maxRecDepth 8192
namespace T31.Axes
open Rims Outer Face Lanes
noncomputable section

structure Duo where
  short : RP
  long : RP
def Duo.funR (p : Duo) (r : ℝ) := if r ≤ Face.C then p.short.atR r else p.long.atR r
def Duo.select (p : Duo) (z : ℕ) := if z = 2 then p.long else p.short
theorem Duo.value (p : Duo) {z : ℕ} {r : ℝ} (h : Coeff.applies z r) :
    (p.select z).atR r = p.funR r := by
  rcases h with ⟨rfl,l⟩|⟨rfl,_,a⟩|⟨rfl,b⟩
  · have a : r ≤ Face.C := l.trans (by norm_num [Face.C])
    simp [select,funR,a]
  · simp [select,funR,a]
  · simp [select,funR,not_le.mpr b]

abbrev Book := ℕ → Duo
def wage (W : ℕ) : P16.Wt := fun u => wt W u
def fee (P : Book) : P16.Tr := fun i => (P i).funR
def plan (T : Outer.Table) (L : Radius) (f : Bool) (W : ℕ) (P : Book) :=
  if f then folded (T.c L).price (wage W) (fee P) else natural (T.c L).price (wage W) (fee P)

def tariff (w : ℕ) := RP.mul (RP.con w) ⟨[112],100,by decide⟩
theorem tariff_eq (w : ℕ) (r : ℝ) : (tariff w).atR r = (w:ℝ)*1.12 := by
  rw [tariff,RP.eval_mul,RP.eval_con,Int.cast_natCast]
  congr 1
  norm_num [RP.atR,Two.ev_cons,Two.ev_nil]

def charge (P : Book) (f : Bool) (W z u l : ℕ) :=
  if f then (P (l+5-u)).select z else ((P l).select z).sub (tariff (wt W u))

variable {T : Outer.Table} {L : Radius} {P : Book} {f : Bool} {N W x j z : ℕ}
theorem bind (hj : j<3) (a : if f then InFold x j else InRange N W x j) :
    PhysicalLabel (plan T L f W P) W x j z (charge P f W z (upperNib x j) (low x j)) := by
  cases f
  · have l : low x j < 9 := (show InRange N W x j from a).2.1
    have d : edge x j / 9 = upperNib x j := by unfold edge;omega
    have m : edge x j % 9 = low x j := by unfold edge;omega
    constructor
    · simp only [plan,natural,Bool.false_eq_true,ite_false,d,wage,wtAt,Int.cast_natCast]
    · intro r hr
      simp only [plan,charge,natural,Bool.false_eq_true,ite_false,d,m,RP.eval_sub,tariff_eq,
        Duo.value _ hr,wage,fee,Int.cast_natCast]
  · have d : 10*j/9=j := by omega
    have m : 10*j%9=j := by omega
    constructor
    · simp only [plan,folded,ite_true,d,wage,wtAt,Int.cast_natCast]
    · intro r hr
      simp only [plan,charge,folded,ite_true,d,m,Duo.value _ hr,fee,route,add_sub_cancel_right]

/-- At each axis there are 36 or 72 possible label pairs, even if a group
contains many thousands of rows. The cap on the indices comes from header. -/
def bill (f : Bool) (N W j u l k : ℕ) :=
  if f then Speed.F.transfer (Lanes.pos N j k) (l+5-u)
  else trg (Lanes.pos N j k) l - adj W u
def money (P : Book) (f : Bool) (N D W b j z : ℕ) (q : Partition) (u l : ℕ) :=
  let p := charge P f W z u l
  let c := fun k => paid p (coordInt N j k) (bill f N W j u l k)
  c (lowerIndex b j) && c (upperIndex b j) &&
    q.check (costs p (mid N D b j)) (floor N b j) (ceil N b j)
def safe (P : Book) (f : Bool) (N D W b j z : ℕ) (q : Partition) :=
  Lanes.every (fun u => Lanes.every (money P f N D W b j z q u) (if f then 6 else 9))
    (if f then 6 else 8)

theorem safe_read {D b : ℕ} {q : Partition} (h : safe P f N D W b j z q = true)
    (a : if f then InFold x j else InRange N W x j) :
    funds f N D W x b j q (charge P f W z (upperNib x j) (low x j)) = true := by
  have v : upperNib x j < (if f then 6 else 8) ∧ low x j < (if f then 6 else 9) := by
    cases f
    · exact ⟨(show InRange N W x j from a).1,(show InRange N W x j from a).2.1⟩
    · exact a
  exact all_true (all_true h _ v.1) _ v.2
end
end T31.Axes
