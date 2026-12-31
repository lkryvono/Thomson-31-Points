module
meta import T31Reader
public import T31.StarExclusion

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 1100000
set_option maxRecDepth 8192
namespace T31.Search.Packed.Wild
noncomputable section

variable {i j w b k x y h : Nat}

def two (w x : Nat) :=
  let u := ones31 w
  Nat.add (Nat.land x (Nat.mul u 1431655765))
    (Nat.land (Nat.shiftRight x 1) (Nat.mul u 1431655765))

def nibble (w x : Nat) :=
  let u := ones31 w
  let r := two w x
  Nat.add (Nat.land r (Nat.mul u 858993459))
    (Nat.land (Nat.shiftRight r 2) (Nat.mul u 858993459))

def bytes (w x : Nat) :=
  let t := nibble w x
  Nat.land (Nat.add t (Nat.shiftRight t 4)) (Nat.mul (ones31 w) 252645135)

theorem nibbleSpec (w x : Nat) : Counted w x 4 (nibble w x) := by
  have a := doubleCount (k:=1) (n:=16*w) (by unfold legalShift; decide) (by omega) (started w x)
  exact doubleCount (k:=2) (n:=8*w) (by unfold legalShift; decide) (by omega) a

theorem onesLe (x a k : Nat) : onesIn x a k≤k := by
  exact Nat.le_trans (List.length_filter_le _ _) (by simp)

theorem byOne (x i h : Nat) : chunk h (x >>> h) i=chunk h x (i+1) := by
  unfold chunk
  rw [Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul,←Nat.pow_add,Nat.mul_succ,Nat.add_comm h]

theorem bytesSpec (w x : Nat) : Counted w x 8 (bytes w x) := by
  intro i hi
  have q : i<4*w := by omega
  have small (j : Nat) (hj : 4*(j+1)≤32*w) : chunk 4 (nibble w x) j≤4 := by
    rw [nibbleSpec _ _ _ hj];exact onesLe _ _ _
  change chunk (2*4) (half w 4 (nibble w x + (nibble w x >>> 4))) i=_
  rw [halfAt (by unfold legalShift;decide) (by omega) q,chunkAdd,byOne,
    nibbleSpec _ _ _ (by omega),nibbleSpec _ _ _ (by omega),onesAdd x _ 4,
    show 4*(2*i)=8*i by omega,show 4*(2*i+1)=8*i+4 by omega]
  intro j hj
  rw [byOne]
  have := small j (by omega)
  have := small (j+1) (by omega)
  omega

theorem byteMax (hi : i<4*w) (x : Nat) : chunk 8 (bytes w x) i≤8 := by
  rw [bytesSpec _ _ _ (by omega)]
  exact onesLe _ _ _

end
end T31.Search.Packed.Wild
