module
import all T31.Fold31
public import T31.WildContract
public import T31.Fan17

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
namespace T31.Search.Packed.Wild.Settle
open CaseGeometry Face P16 Finset Rims Lanes FP
noncomputable section
variable {p : Price} {t : P16.Tr} {i j k a b c x y z u v w : ℕ} {d : ℤ}

def Bought (f : Fold) (a b c : ℕ) (d : ℤ) :=
  foldValid f.p f.W f.T a b c (d + B (a/6) + B (b/6) + B (c/6) - f.add)

variable {f : Fold}

theorem Bought.swap (h : Bought f i j k d) : Bought f j i k d := by
  unfold Bought at *
  rw [add_right_comm d]
  exact h.swap

theorem Bought.rot (h : Bought f i j k d) : Bought f j k i d := by
  unfold Bought at *
  rw [add_right_comm (d+_), add_right_comm d]
  exact h.rot

theorem enough (h : f.Valid) (hi : i<36) (hj : j<36) (hk : k<36)
    (le : d+B (i/6)+B (j/6)+B (k/6) ≤ f.raw i j k + f.add) : Bought f i j k d := by
  intro r s u dom
  exact le_trans (Int.cast_le.mpr (sub_le_iff_le_add.mpr le)) (h.faces i j k hi hj hk r s u dom)

private theorem diagonalCheck :
    (List.range 6).all (fun i => (List.range 6).all fun j => (List.range 6).all fun k =>
      decide (B i + B j + B k ≤ Fold31.sample.raw (7*i) (7*j) (7*k) + Fold31.add)) = true := by
  decide +kernel

theorem diagonal (h : (Fold31.scheme p t).Valid) (hi : i<6) (hj : j<6) (hk : k<6) :
    Bought (Fold31.scheme p t) (7*i) (7*j) (7*k) 0 := by
  apply enough h (by omega) (by omega) (by omega)
  have hc := diagonalCheck
  simp only [List.all_eq_true,List.mem_range,decide_eq_true_eq] at hc
  rw [zero_add,show 7*i/6=i by omega,show 7*j/6=j by omega,show 7*k/6=k by omega]
  exact hc i hi j hj k hk

def adjust (x y z a b c : ℕ) := corr x a b c + corr y b c a + corr z c a b

theorem corrComm (x i j k : ℕ) : corr x i j k = corr x i k j := by
  unfold corr index;rw [min_comm (j/6),max_comm (j/6)]

theorem actRot (x y z a b c : ℕ) : adjust y z x b c a = adjust x y z a b c := by
  unfold adjust;ac_rfl

theorem actSwap (x y z a b c : ℕ) : adjust y x z b a c = adjust x y z a b c := by
  unfold adjust
  rw [corrComm y b a c,corrComm x a c b,corrComm z c b a,add_comm (corr y _ _ _)]

theorem sortedLine (h : (Fold31.scheme p t).Valid) {fee stride : ℕ}
    (line : Good stride (rank 6 (sort ⟨x,y,z⟩)) fee)
    (hx : x<50) (hy : y<50) (hz : z<50)
    (ha : a<36) (hb : b<36) (hc : c<36)
    (xa : Fits x a) (yb : Fits y b) (zc : Fits z c) :
    Bought (Fold31.scheme p t) a b c (1000*((fee:ℤ)-stride-adjust x y z a b c)) := by
  have yes {x' y' z' a' b' c' : ℕ} (xy : x'≤y') (yz : y'≤z') (zu : z'<50)
      (hs : (⟨x',y',z'⟩ : Three ℕ)=sort ⟨x,y,z⟩)
      (aa : a'<36) (bb : b'<36) (cc : c'<36)
      (x1 : Fits x' a') (y1 : Fits y' b') (z1 : Fits z' c') :
      Bought (Fold31.scheme p t) a' b' c' (1000*((fee:ℤ)-stride-adjust x' y' z' a' b' c')) := by
    have pay := line x' y' z' xy yz zu (congrArg (rank 6) hs) a' b' c' aa bb cc x1 y1 z1
    have hl : 1000*((fee:ℤ)-stride-adjust x' y' z' a' b' c') + B (a'/6)+B (b'/6)+B (c'/6) ≤
        Fold31.sample.raw a' b' c' + Fold31.add := by
      unfold adjust;omega
    exact enough h aa bb cc hl
  rcases le_total x y with xy|yx
  · rcases le_total y z with yz|zy
    · exact yes xy yz hz (by dsimp only [sort]; congr 1 <;> omega) ha hb hc xa yb zc
    rcases le_total x z with xz|zx
    · rw [←actRot x y z a b c,←actSwap y z x b c a,←actRot z y x c b a,←actRot y x z b a c]
      exact (yes xz zy hy (by dsimp only [sort]; congr 1 <;> omega) ha hc hb xa zc yb).rot.swap.rot.rot
    rw [←actRot x y z a b c,←actRot y z x b c a]
    exact (yes zx xy hy (by dsimp only [sort]; congr 1 <;> omega) hc ha hb zc xa yb).rot
  · rcases le_total x z with xz|zx
    · rw [←actSwap x y z a b c]
      exact (yes yx xz hz (by dsimp only [sort]; congr 1 <;> omega) hb ha hc yb xa zc).swap
    rcases le_total y z with yz|zy
    · rw [←actRot x y z a b c]
      exact (yes yz zx hx (by dsimp only [sort]; congr 1 <;> omega) hb hc ha yb zc xa).rot.rot
    rw [←actSwap x y z a b c,←actRot y x z b a c,←actRot x z y a c b]
    exact (yes zy yx hx (by dsimp only [sort]; congr 1 <;> omega) hc hb ha zc yb xa).rot.swap

end
end T31.Search.Packed.Wild.Settle
