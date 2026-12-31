module
public import T31.Chunk4

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane.Block
open Cert Finset
noncomputable section

variable {f : Row} {n : ℕ}

theorem Bound.more {x y a b : ℕ} {u v : Row} (t : Bound n x (a*2^61) u) (k : Bound n y (b*2^61) v) :
    Bound n (x+y) ((a+b)*2^61) (fun i => u i+v i) := by
  rw [add_mul]
  exact t.add k

def Small6 (p : ℕ) := ∀ j, j<6 → lane p j < 2^56

theorem limit_diff {x : ℕ} (a : x<2^56) : diff x U < 2^56 := bound_diff a (by decide)
theorem limit6 {a b c d e k : ℕ} (u : a<2^56) (v : b<2^56) (s : c<2^56) (t : d<2^56)
    (w : e<2^56) (q : k<2^56) : diff a U+diff b U+diff c U+diff d U+diff e U+diff k U ≤ ctr := by
  have := limit_diff u
  have := limit_diff v
  have := limit_diff s
  have := limit_diff t
  have := limit_diff w
  have := limit_diff q
  unfold ctr
  omega

theorem own_pack {p : ℕ} (a : Columns n f) (s : Small6 p) :
    Bound n (own4 (rep 128 n) f p) (2*bulk) (fun i => own4 1 (Slice f i) p) := by
  have t := (a.prod (k:=3) (by decide) (lane p 0) U).more (a.prod (k:=1) (by decide) (lane p 1) U)
  have t := t.more (a.prod (k:=27) (by decide) (lane p 2) U)
  have t := t.more (a.prod (k:=29) (by decide) (lane p 3) U)
  have t := t.more (a.prod (k:=31) (by decide) (lane p 4) U)
  have t := t.more (a.prod (k:=1) (by decide) (lane p 5) U)
  exact t.unbias (limit6 (s 0 (by decide)) (s 1 (by decide)) (s 2 (by decide))
    (s 3 (by decide)) (s 4 (by decide)) (s 5 (by decide)))

theorem angle_pack {m x y z k : ℕ} (a : Columns n f) (u : m<2^56) (v : x<2^56)
    (s : y<2^56) (t : z<2^56) (q : k<395) :
    Bound n (anglesK (rep 128 n) f m x y z k) (2*bulk) (fun i => anglesK 1 (Slice f i) m x y z k) := by
  have r := ((a.field k (by omega)).left m).more (a.prod (k:=k+1) (by omega) x m)
  have r := r.more (a.prod (k:=k+3) (by omega) y m)
  have r := r.more (a.prod (k:=k+5) (by omega) z m)
  have h : m+diff x m+diff y m+diff z m ≤ ctr := by
    have := bound_diff v u
    have := bound_diff s u
    have := bound_diff t u
    unfold ctr
    omega
  exact r.unbias h

theorem inv_diff {x : ℕ} (h : x<2^56) : diff (2*U-x) U = diff x U := by
  change 2*U-x-U + (U-(2*U-x)) = x-U+(U-x)
  unfold U
  omega

theorem neg_pack {p : ℕ} (a : Columns n f) (h : p<2^56) :
    Bound n (unbiased (rep 128 n) (diff p U) (pmul f 1 (2*U-p) U)) (2*bulk)
       (fun i => unbiased 1 (diff p U) (pmul (Slice f i) 1 (2*U-p) U)) := by
  have r := a.prod (k:=1) (by decide) (2*U-p) U
  rw [inv_diff h] at r
  exact r.unbias (le_trans (limit_diff h).le (by decide))

end
end T31.One.Lane.Block
