module
public import T31.Pays16

@[expose] public section
set_option maxRecDepth 8192
namespace T31.Lanes
open Speed
noncomputable section

def ix (x y z : ℕ) := x+3*y+9*z
def lowerIndex (b j : ℕ) := if Nat.beq b 8 then 0 else Nat.land (Nat.shiftRight b j) 1
def upperIndex (b j : ℕ) := if Nat.beq b 8 then 2 else Nat.add (lowerIndex b j) 1
def isEnd (b j i : ℕ) := i=lowerIndex b j ∨ i=upperIndex b j
def pair (b j : ℕ) (f : ℕ → ℕ) := Nat.land (f (lowerIndex b j)) (f (upperIndex b j))
def pass (f : Bool) (g : F.Shared) (b : ℕ) :=
  pair b 2 fun z => pair b 1 fun y => pair b 0 fun x => ge f g (ix x y z) b

variable {b j i k x y z : ℕ} {f : Bool} {g : F.Shared}
theorem end_lt (h : isEnd b j i) : i<3 := by
  have a : Nat.land (Nat.shiftRight b j) 1 ≤ 1 := Nat.and_le_right
  rcases h with rfl|rfl
  · unfold lowerIndex; split <;> omega
  · unfold upperIndex; split
    · decide
    · rename_i e; rw [lowerIndex,if_neg e]
      exact Nat.succ_lt_succ (Nat.lt_succ_of_le a)

theorem index (hx : x<3) (hy : y<3) (hz : z<3) :
    ix x y z < 27 ∧ tier (ix x y z) = x ∧ mid (ix x y z) = y ∧ top (ix x y z) = z := by
  unfold tier mid top ix
  omega

theorem pair_flag {p : ℕ → ℕ} (a : flag k (pair b j p)) (e : isEnd b j i) :
    flag k (p i) := by
  rw [pair,flag_and] at a
  exact e.elim (fun h => h.symm ▸ a.1) (fun h => h.symm ▸ a.2)

theorem corner_flag (h : flag k (pass f g b)) (hx : isEnd b 0 x) (hy : isEnd b 1 y)
    (hz : isEnd b 2 z) : flag k (ge f g (ix x y z) b) :=
  by
    unfold pass at h
    have e := pair_flag (p:=fun z => pair b 1 fun y => pair b 0 fun x => ge f g (ix x y z) b) h hz
    have a := pair_flag (p:=fun y => pair b 0 fun x => ge f g (ix x y z) b) e hy
    exact pair_flag (p:=fun x => ge f g (ix x y z) b) a hx

def vCheck (N V i : ℕ) :=
  let v := pt V i
  roomWord v && Fix.checkV (pos N 0 (tier i)) (pos N 1 (mid i)) (pos N 2 (top i)) v
def vAll (N V : ℕ) := every (vCheck N V) 27

variable {N W T V B n : ℕ}
theorem check_ix (h : vAll N V = true) (hx : x<3) (hy : y<3) (hz : z<3) :
    roomWord (pt V (ix x y z)) = true ∧
    Fix.checkV (pos N 0 x) (pos N 1 y) (pos N 2 z) (pt V (ix x y z)) = true := by
  obtain ⟨r,a,b,c⟩ := index hx hy hz
  have z := all_true (p:=vCheck N V) h _ r
  simpa only [vCheck,a,b,c,Bool.and_eq_true] using z

theorem tips_pay (h : header f N W n T = true) (hk : k<n) (hv : vAll N V = true)
    (hl : penalty B b < 2^59) (p : flag k (pass f (shared f N W V B n T) b))
    (hx : isEnd b 0 x) (hy : isEnd b 1 y) (hz : isEnd b 2 z) :
    (Fix.vertex (pt V (ix x y z)) (pay f N W (row T k) 0 x) (pay f N W (row T k) 1 y)
      (pay f N W (row T k) 2 z)).Pays (wtAt W (row T k) 0) (wtAt W (row T k) 1)
      (wtAt W (row T k) 2) (target f (row T k)) (penalty B b) := by
  obtain ⟨r,a,b,c⟩ := index (end_lt hx) (end_lt hy) (end_lt hz)
  have e := (check_ix hv (end_lt hx) (end_lt hy) (end_lt hz)).1
  have q := ge_pays h r hk e hl (corner_flag p hx hy hz)
  rw [tip,a,b,c] at q
  exact q
end
end T31.Lanes
