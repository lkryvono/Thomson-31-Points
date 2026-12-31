module
public import T31.Short13

@[expose] public section
set_option maxRecDepth 8192
namespace T31.Words
open Speed CAP Lanes
noncomputable section

variable {N T M W Z a L Sp k b i d c V slots tape : ℕ}

theorem matByRow (Sp : ℕ) (hb : b<48) (hi : i<48) :
    price (G.byRow Sp) b i = money (G.get Sp b) := by
  unfold price mat
  rw [byRow_eq]
  have z : ∀ j<2304, G.get Sp (j/48)<2^96 := fun _ _ => slot_lt ..
  rw [show G.get _ (48*b+i) = _ from slot_packSum _ _ _ z (48*b+i) (by omega),
    show (48*b+i)/48 = b by omega]

/-- At one actual face with assigned adjacent bins. R includes all three
corner debits. Δ is the angle excess over the degree mean, times 10^7. -/
def Raw (T W b i : ℕ) (R Δ : ℝ) :=
  ∀ j<7, price (G.mat T j) b i ≤ R + slope (at64 W j)*Δ
def mixed (T M W Z a L Sp : ℕ) :=
  G.shortShare T M W Z a L (G.byRow Sp) 8 &&
  G.narrow 2304 (G.byRow Sp) && (List.range 8).all (narrowMix W Z a L)

theorem mixed_small (h : mixed T M W Z a L Sp = true) (hk : k<8) : Small 2304 (G.mat M k) := by
  rw [mixed,Bool.and_eq_true,Bool.and_eq_true] at h
  exact small_section (readShort h.1.1 hk).2

theorem weighted (h : mixed T M W Z a L Sp = true) (hb : b<48) (hi : i<48)
    {R Δ : ℝ} (raw : Raw T W b i R Δ) (hk : k<8) :
    price (G.mat M k) b i ≤ fee a R (requested (at64 Z k)) Δ (money (G.get Sp b)) := by
  rw [mixed,Bool.and_eq_true,Bool.and_eq_true,List.all_eq_true] at h
  obtain ⟨hl,hs⟩ := readShort h.1.1 hk
  have g := h.2 k (List.mem_range.mpr hk)
  have m := section_mix hs g h.1.2
  rw [← matByRow Sp hb hi]
  apply mix_sound m (show 48*b+i<2304 by omega) (raw _ (by omega)) (raw _ (by omega))
  simp

def thin (N T M W Z a L Sp slots tape V : ℕ) :=
  G.admissible N slots M && mixed T M W Z a L Sp && Nat.blt V (2^47) &&
    G.cyclic M slots tape V 48

theorem sectorSum (h : thin N T M W Z a L Sp slots tape V = true)
    (hb : b<48) (hc : c<48) (hd : d<48) (hi : i<48)
    {A B C D p q r s : ℝ} (z : p+q+r+s=0) (u : Raw T W b c A p) (v : Raw T W c d B q)
    (w : Raw T W d i C r) (x : Raw T W i b D s) :
    money V ≤ (a:ℝ)*(A+B+C+D)/3000000 + (money (G.get Sp b)+money (G.get Sp c)+
      money (G.get Sp d)+money (G.get Sp i)) := by
  simp only [thin,Bool.and_eq_true,Nat.blt_eq] at h
  obtain ⟨⟨⟨e,f⟩,g⟩,y⟩ := h
  obtain ⟨k,hk,hcst⟩ := cyclic e (fun _ => mixed_small f) hb hi g y
  have l := weighted f hb hc u hk
  have m := weighted f hc hd v hk
  have n := weighted f hd hi w hk
  have o := weighted f hi hb x hk
  unfold fee at l m n o
  have j := congrArg (fun t => requested (at64 Z k)*t) z
  linarith only [j,l,m,n,o,hcst c hc d hd]
end
end T31.Words
