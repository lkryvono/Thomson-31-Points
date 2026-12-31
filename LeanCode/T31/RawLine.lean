module
public import T31.LineJet
public import T31.FixRoot

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane.Fix
open Cert T31.Face
noncomputable section

set_option maxRecDepth 8192
def rawW (d : Data) (z n j : ℕ) := big + at40 z (n*d.k+j)
def rawB (d : Data) (n j : ℕ) := big + at56 d.B (n*d.k+j) - pad
def rawT (d : Data) (n i j : ℕ) :=
  big + atN d.sb 48 ((n*3+i)*d.k+j) - 1099511627776

theorem rawW_ok (d : Data) (z n j : ℕ) : Tiny (rawW d z n j) (2^34) := by
  have b : at40 z (n*d.k+j) < 2^40 := fetch_lt ..
  unfold rawW
  constructor <;> omega
theorem rawB_ok (d : Data) (n j : ℕ) : Tiny (rawB d n j) (2^50) := by
  have b : at56 d.B (n*d.k+j) < 2^56 := fetch_lt ..
  unfold rawB pad
  constructor <;> omega
theorem rawT_ok (d : Data) (n i j : ℕ) : Tiny (rawT d n i j) (2^42) := by
  have b := fetch_lt d.sb 48 ((n*3+i)*d.k+j)
  unfold rawT
  constructor <;> omega

theorem val_W (d : Data) (z n j : ℕ) :
    val (rawW d z n j) = weight40 d z n j := by simp [val,rawW,weight40]
theorem val_B (d : Data) (n j : ℕ) : val (rawB d n j) = offset56 d n j := by
  have p : pad ≤ big := by decide +kernel
  rw [val,rawB,Nat.cast_sub (p.trans (Nat.le_add_right ..)),Nat.cast_add]
  change ((big:ℝ)+↑(at56 d.B (n*d.k+j)) - ↑pad - ↑big)/scale =
    (↑(at56 d.B (n*d.k+j))-↑pad)/scale
  ring
theorem val_del {u : ℕ} (p : u≤big) (x : ℕ) : val (big+x-u) = ((x:ℝ)-u)/scale := by
  rw [val,Nat.cast_sub (p.trans (Nat.le_add_right ..)),Nat.cast_add,add_sub_assoc,add_sub_cancel_left]
theorem val_T (d : Data) (n i j : ℕ) : val (rawT d n i j) = target48 d n i j :=
  val_del (u:=1099511627776) (by decide +kernel) (atN d.sb 48 ((n*3+i)*d.k+j))

def arc (d : Data) (l : ℕ) (f : ℕ → ℕ) := ext (at40 d.kn l) (at40 d.kn (l+1)) (f l) (f (l+1))
def arcI (d : Data) (l x y : ℕ) (f : ℕ → ℕ) :=
   linear (at40 d.kn l) (at40 d.kn (l+1)) x y (f l) (f (l+1))
theorem arc_at (d : Data) (l : ℕ) (f : ℕ → ℕ) (s : ℝ) : (arc d l f).At s := ext_at ..
theorem arcE {d : Data} {x y l m : ℕ} {s : ℝ}
    (h : Slab (at40 d.kn l) (at40 d.kn (l+1)) x y s) {f : ℕ → ℕ}
    (p : ∀ i, Tiny (f i) m) (z : m ≤ 10^44 := by decide) :
    JE (arcI d l x y f) (arc d l f) s m m 0 := h.je (p _) (p _) z
theorem arc_eval {d : Data} {l : ℕ} {s t : ℝ} (k : knots d = true)
    (p : Piece d s l t) {f : ℕ → ℕ} {F : ℕ → ℝ} (v : ∀ j, val (f j) = F j) :
    (arc d l f).v s = pieceFun d F s := by
  have h := knots_lt k p.last
  unfold knot at h
  have lt : at40 d.kn l < at40 d.kn (l+1) :=
    Nat.cast_lt (α:=ℝ) |>.mp ((div_lt_div_iff_of_pos_right scale_pos).mp h)
  rw [p.eval k,arc,p.atR]
  exact (ext_mix (f l) (f (l+1)) lt t).trans (by rw [v,v];rfl)

end
end T31.One.Lane.Fix
