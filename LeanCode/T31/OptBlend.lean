module
meta import T31Reader
public import T31.OptNibble

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 1100000
set_option maxRecDepth 8192
namespace T31.Search.Packed.Wild
noncomputable section

variable {i j w b k x y h : Nat}

def blend (y : Nat) : Nat → Nat
 | 0 => 0
 | k+1 => y+blend y k*256

theorem times256 (x i : Nat) : chunk 8 (x*256) (i+1)=chunk 8 x i := by
  rw [cStep,Nat.mul_div_cancel _ (by decide : 0<256)]

theorem blendSafe (h : ∀ i, i<4*w → chunk 8 x i≤8) (hk : k≤4) (hi : i<4*w) :
    chunk 8 (blend x k) i≤k*8 := by
  induction k generalizing i with
  | zero => simp [blend,chunk]
  | succ k ih =>
    have sm (j) (hj : j<4*w) : chunk 8 (blend x k*256) j≤k*8 := by
      cases j with
      | zero => simp [chunk]
      | succ j => rw [times256];exact ih (by omega) (by omega)
    rw [blend,chunkAdd]
    · have := sm i hi;have := h _ hi;omega
    · intro j hj
      have := sm j (by omega);have := h j (by omega);omega

theorem blendSucc (h : ∀ i, i<4*w → chunk 8 x i≤8) (hk : k<4) (hi : i+1<4*w) :
    chunk 8 (blend x (k+1)) (i+1)=chunk 8 x (i+1)+chunk 8 (blend x k) i := by
  rw [blend,chunkAdd,times256]
  intro j hj
  have sm := h j (by omega)
  cases j with
  | zero => simp [chunk] at *;omega
  | succ j =>
    rw [times256]
    have := blendSafe h (by omega : k≤4) (by omega : j<4*w)
    omega

theorem blendOne (x : Nat) : blend x 1=x := by simp [blend]
theorem blendFour (x : Nat) : blend x 4=x*16843009 := by simp only [blend];omega

theorem totalByte (hi : i<w) (x : Nat) :
    chunk 8 (bytes w x*16843009) (4*i+3)=onesIn x (32*i) 32 := by
  have h (r) (hr : r<4*w) := byteMax hr x
  rw [←blendFour,blendSucc h (by decide) (by omega),blendSucc h (by decide) (by omega),
    blendSucc h (by decide) (by omega),blendOne]
  have z (r) (hr : r≤3) :
      chunk 8 (bytes w x) (4*i+r)=onesIn x (32*i+8*r) 8 := by
    rw [bytesSpec _ _ _ (by omega),show 8*(4*i+r)=32*i+8*r by omega]
  have e0 := z 0 (by decide)
  simp only [Nat.add_zero,Nat.mul_zero] at e0
  rw [z 3 (by decide),z 2 (by decide),z 1 (by decide),e0,
    onesAdd x _ 16,onesAdd x _ 8,onesAdd x _ 8]
  simp only [Nat.add_assoc,show 8*3=24 by decide,show 8*2=16 by decide,Nat.mul_one,show 16+8=24 by decide]
  omega

end
end T31.Search.Packed.Wild
