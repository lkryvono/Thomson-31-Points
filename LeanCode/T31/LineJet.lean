module
public import T31.LineEnc
public import T31.FixJet

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane.Fix
open Cert T31.Face
noncomputable section

open Set
variable {a b l r x y m : ℕ} {s : ℝ}

theorem ridge {a b : ℕ} :
    minN a b ≤ a ∧ minN a b ≤ b ∧ a ≤ maxN a b ∧ b ≤ maxN a b := by
  change a-(a-b) ≤ a ∧ a-(a-b) ≤ b ∧ a≤a+(b-a) ∧ b≤a+(b-a)
  omega

theorem extEnc (a b : ℕ) (p : l<r) (g : l≤x) (h : x≤y) (k : y≤r)
    (hs : s ∈ Icc (measuredP x) (measuredP y)) :
    Enc (linear l r x y a b).x ((ext l r a b).v s) := by
  let c := minN (interpN l r a b x) (interpN l r a b y)
  let d := maxN (interpN l r a b x) (interpN l r a b y)
  refine enclose_div (n:=r-l) (u:=c) (v:=d) (show 0<r-l by omega) ?_ ?_ <;>
    obtain ⟨t,ht,eq⟩ := mix_exists hs.1 hs.2
  all_goals
    let F := fun w => ((big:ℝ)+scale*(ext l r a b).v w)*↑(r-l:ℕ)
    have e : F s = mixR t (F (measuredP x)) (F (measuredP y)) := by
      unfold F
      rw [← eq,ext_mid]
      unfold mixR
      ring
    rw [show ((big:ℝ)+scale*(ext l r a b).v s)*↑(r-l:ℕ) = F s from rfl,e]
    unfold F
    rw [ext_end a b p g (h.trans k),ext_end a b p (g.trans h) k]
    obtain ⟨h0,h1,h2,h3⟩ := ridge (a:=interpN l r a b x) (b:=interpN l r a b y)
    have z := mix_in' ht (x:=(c:ℝ)) (y:=(d:ℝ)) ⟨Nat.cast_le.mpr h0,Nat.cast_le.mpr h2⟩
      ⟨Nat.cast_le.mpr h1,Nat.cast_le.mpr h3⟩
    first | exact z.1 | exact z.2

structure Slab (l r x y : ℕ) (s : ℝ) : Prop where
  width : 128+l≤r
  lo : l≤x
  order : x≤y
  hi : y≤r
  atS : s ∈ Icc (measuredP x) (measuredP y)

theorem e0 : E ⟨big,big⟩ 0 0 := by
  refine ⟨⟨?_,?_⟩,?_⟩ <;> simp [val]

theorem Slab.je (h : Slab l r x y s) (u : Tiny a m) (v : Tiny b m)
    (z : m ≤ 10^44 := by decide) :
    JE (linear l r x y a b) (ext l r a b) s m m 0 := by
  have p := h.width
  have lt : l<r := by omega
  have dom : s ∈ Icc (measuredP l) (measuredP r) :=
    ⟨le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr h.lo) scale_pos.le) h.atS.1,
     le_trans h.atS.2 (div_le_div_of_nonneg_right (Nat.cast_le.mpr h.hi) scale_pos.le)⟩
  exact ⟨⟨extEnc a b lt h.lo h.order h.hi h.atS,tiny_ext u v lt dom⟩,extSlope u v p z,e0⟩

end
end T31.One.Lane.Fix
