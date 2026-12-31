module
public import T31.ColumnTags

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane
open Cert Finset
noncomputable section

def angWord (d : Data) (i : ℕ) (g : PGrid) :=
  g.h0 * weight d i 0 + g.h1 * weight d i 1 + g.h2 * weight d i 2
def angN (d : Data) (i : ℕ) (g : PGrid) (r : ℕ) :=
  read168 g.h0 r * weight d i 0 + read168 g.h1 r * weight d i 1 + read168 g.h2 r * weight d i 2
def raised (x : ℕ) (d : Data) (i : ℕ) (g : PGrid) (r : ℕ) :=
  lanePrice x r * unit + angN d i g r
def dueN (g : QBGrid) (v : VP) (r : ℕ) := money g v r + (off-3*ctr)*unit

theorem ang_pack (d : Data) (i : ℕ) {g : QBGrid} (a : GeoColumns g) :
    angWord d i g.g = pack 168 g.g.n (angN d i g.g) := by
  unfold angWord
  rw [← pack_get a.h0.1,← pack_get a.h1.1,← pack_get a.h2.1,pack_mul,pack_mul,pack_mul,pack_add,pack_add]
  rfl

theorem raised_fit (x : ℕ) (d : Data) (i : ℕ) {g : QBGrid} (a : GeoColumns g) :
    Fits 117 g.g.n (raised x d i g.g) := by
  intro r hr
  have b (z j : ℕ) (q : Sized g.g.n 40 z) : read168 z r * weight d i j ≤ 2^40*2^40 :=
    Nat.mul_le_mul (q.2 _ hr).le (show weight d i j < 2^40 from get_lt ..).le
  have h0 := b _ 0 a.h0
  have h1 := b _ 1 a.h1
  have h2 := b _ 2 a.h2
  have t := topPrice x r
  unfold raised angN unit
  omega

theorem due_fit {x : ℕ} {v : VP} {g : QBGrid} (a : GeoColumns g) (b : RowsOK v) :
    Fits 117 g.g.n (filtered x (dueN g v)) := by
  apply fit_filter
  intro r hr
  have := small_money a b hr
  unfold dueN off ctr unit
  omega

def Hits (g : QBGrid) (v : VP) (x : ℕ) :=
  ∀ r, r<g.g.n → onN x r = true → (nodesOn g v r 0).card = 1 ∧ (nodesOn g v r 1).card = 1 ∧
      (nodesOn g v r 2).card = 1

theorem due_pack {v : VP} {g : QBGrid} {x : ℕ} (h : Hits g v x) :
    pack 168 g.g.n (filtered x (rowSum g v)) - (rep 168 g.g.n &&& (x >>> 36))*totalTag +
      (rep 168 g.g.n &&& (x >>> 36))*((off-3*ctr)*unit) =
    pack 168 g.g.n (filtered x (dueN g v)) := by
  have val (r) (hr : r<g.g.n) (a : onN x r = true) : countN g v r = totalTag := by
    obtain ⟨u,w,z⟩ := h r hr a
    unfold countN totalTag
    rw [u,w,z,one_mul,one_mul,one_mul]
  rw [take_tag,pack_sub (by
    intro i hi
    cases t : onN x i
    · simp [filtered,t]
    simp [filtered,t,rowSum,val i hi t])]
  rw [Nat.and_comm (rep ..),low_bit (by decide : 0<168),flags,pack_mul,pack_add]
  apply pack_eq
  intro r hr
  cases t : onN x r
  · simp [flag,filtered,← show onN x r = maskbit (x >>> 36) 168 r by rfl,t]
  simp [flag,filtered,← show onN x r = maskbit (x >>> 36) 168 r by rfl,t,rowSum,val r hr t,dueN]

end
end T31.One.Lane
