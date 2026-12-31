module
meta import T31Reader
public import T31.Diagnose
public import T31.ExtractBad
public import T31.Output
public import T31.Layout

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
namespace T31.Search.Packed
noncomputable section

theorem protectedLanes {v w : Nat} (h : Nat.land v (Words.guard w) = 0) : Small w v := by
  apply smallFrom
  intro i hi
  have g : bit (Words.guard w) i 31 = true := by
    rw [←laneBit _ _ (by decide),topLane hi]
    decide
  apply Bool.eq_false_iff.mpr
  intro b
  have k := (andBit v (Words.guard w) i 31).mpr ⟨b,g⟩
  have e : v &&& Words.guard w = 0 := h
  rw [e,bit,Nat.zero_testBit] at k
  contradiction

theorem smaller {x y w : Nat} (q : Small w (Nat.lor x y)) : Small w x ∧ Small w y := by
  have e : ∀ i, i<w → ¬(bit x i 31 = true ∨ bit y i 31 = true) :=
    fun i hi k => Bool.eq_false_iff.mp (smallBit q hi) ((orBit x y i 31).mpr k)
  exact ⟨smallFrom (fun i h => Bool.eq_false_iff.mpr (fun k => e i h (.inl k))),
    smallFrom (fun i h => Bool.eq_false_iff.mpr (fun k => e i h (.inr k)))⟩

theorem leftZero {u v : Nat} (h : Nat.lor u v = 0) : u=0 := (Nat.or_eq_zero_iff.mp h).1
theorem rightZero {u v : Nat} (h : Nat.lor u v = 0) : v=0 := (Nat.or_eq_zero_iff.mp h).2

theorem xorMatch {x y : Nat} (h : Nat.xor x y = 0) : x=y := xorOK h
variable (t : Tables31) (s : State31) (w b x l c : Nat) (p : Move31)
theorem eightEq (ok : (branch31 t s (args w b x l c) p).bad=0) : threshold (degree w s) 8 = ones31 w*t.d8 :=
  (d8 t s w b x l c p).symm.trans (xorMatch (eightRaw t s w b x l c p ok))
theorem baseLow (ok : (branch31 t s (args w b x l c) p).bad=0) : Small w (leftEnd31 t s (args w b x l c) p) ∧ Small w b ∧ Small w l := by
  rewrite [endRestore]
  rw [smoothEq] at ok
  have raw : Nat.land ((((((endPlain t s (args w b x l c) p ||| b) ||| Words.chosen w x) |||
      Words.hole w c) ||| l) ||| x) ||| ((c >>> 6) &&& (ones31 w*3))) (Words.guard w) = 0 := by
    extract31 ok "LLLLLLLLRR"
  have k := protectedLanes (w:=w) raw
  have pl := smaller (smaller (smaller k).1).1
  have ab := smaller (smaller (smaller pl.1).1).1
  exact ⟨ab.1,ab.2,pl.2⟩

end
end T31.Search.Packed
