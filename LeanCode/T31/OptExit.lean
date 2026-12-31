module
meta import T31Reader
public import T31.OptEnd

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 1100000
set_option maxRecDepth 8192
namespace T31.Search.Packed.Wild
noncomputable section

-- A proof may name all rows that fail the strict fold inequality. They are
-- ordinary archive rows. Each must be handled by a separate argument.
def oneExcept (m : Method) (t : Tables31) (a : Advice) (s : Run31) (out : Nat → Nat) (j : Nat) :=
  let p := tile m t a s j
  let bill := p.done (m.find p)
  ((p.size ^^^ a.size) ||| (p.slice ^^^ a.rows)) |||
    ((p.fault ||| p.malformed) ||| ((p.active ^^^ bill.filled) ||| (p.finish bill ^^^ out j)))

def payExcept (m : Method) (t : Tables31) (a : Advice) (s : Run31) (out : Nat → Nat) :=
  routing m a s ||| seen (oneExcept m t a s out) (pieces m a)

def ExitAt (m : Method) (a : Advice) (out : Nat → Nat) (k : Nat) :=
  k<a.cuts ∧ bit (out (k/span m a)) (2*(k%span m a)) 0=true

variable {p : Packet} {T : Target} {v : View} {row : Row} {i j k n : Nat} {f : Nat → Nat}
    {m : Method} {t : Tables31} {Ω : Family} {a : Advice} {s : Run31} {out : Nat → Nat}

theorem outstanding (d : Draw p i T v row) (alive : Live p.maps.active i)
    (tab : TableOK p.t T p.cost p.slice p.size)
    (same : Exact p f) (h : Checked p) (r : p.malformed=0) (full : p.active=(p.done f).filled) :
    bit (p.finish (p.done f)) (2*i) 0=true := by
  obtain ⟨n,q⟩ := lengthOK h.order d.width
  have le := faceBound d h q r full same tab
  have sm : Small (2*p.w) p.bound := fun _ hi => (limitEq r hi).2
  have li : 2*i<2*p.w := by have := d.width;omega
  rw [Packet.finish,cutBit]
  refine ⟨padLive d.width alive 0 (by decide),?_⟩
  rw [testOver li (by decide) (fitsLimit _ _) (limited _ _) sm,decide_eq_false_iff_not]
  exact Nat.not_lt_of_ge (Nat.le_trans (limitAt li _) le)

theorem covered (ok : payExcept m t a s out=0) (h : Proper T t v) (e : Encoded t row v)
    (seenRow : Receipt true row s.archive) (prices : obligation t a T) :
    ∃ k, ExitAt m a out k ∧ Live (moved a s).active k ∧ agreesAt row (moved a s) k := by
  have zero : (moved a s).bad=0 := leftZero (leftZero (leftZero ok))
  have active : Nat.xor (moved a s).active (mask31 (Nat.mul 32 a.cuts))=0 :=
    rightZero (leftZero (leftZero ok))
  have width : a.cuts≤pieces m a*span m a := Nat.le_of_sub_eq_zero (rightZero (leftZero ok))
  obtain ⟨k,live,eq⟩ := exported seenRow (foldTracks s a.route a.stages) zero
  have cut := inMask active live
  have lt := Nat.lt_of_lt_of_le cut width
  let w := span m a
  let j := k/w
  let i := k%w
  have pos : 0<w := Nat.two_pow_pos _
  have jlt : j<pieces m a := (Nat.div_lt_iff_lt_mul pos).mpr lt
  have eqk : j*w+i=k := by dsimp only [j,i];rw [Nat.mul_comm];exact Nat.div_add_mod _ _
  let p := tile m t a s j
  have check : oneExcept m t a s out j=0 := seenNone (rightZero ok) jlt
  have roweq : p.slice=a.rows := xorMatch (rightZero (leftZero check))
  have sizeeq : p.size=a.size := xorMatch (leftZero (leftZero check))
  have read : Draw p i T v row := ⟨Nat.mod_lt k pos,shiftReadAt eqk eq,h,e⟩
  have due : TableOK p.t T p.cost p.slice p.size := by rw [roweq,sizeeq];exact prices
  have useful := rightZero check
  have valid : p.fault=0 := leftZero (leftZero useful)
  have full : p.active=(p.done (m.find p)).filled := xorMatch (leftZero (rightZero useful))
  have mask : p.finish (p.done (m.find p))=out j := xorMatch (rightZero (rightZero useful))
  have mark := outstanding read (shiftActiveAt eqk live) due (m.valid p) (checked valid)
    (rightZero (leftZero useful)) full
  rw [mask] at mark
  exact ⟨k,⟨cut,mark⟩,live,eq⟩

theorem clearExcept (faces : ∀ T v, Ω T v → Proper T t v → obligation t a T)
    (ok : payExcept m t a s out=0)
    (handled : ∀ k, ExitAt m a out k → ∀ r, agreesAt r (moved a s) k →
      ∀ T v, Ω T v → Proper T t v → Encoded t r v → False) : Star.Cleared t Ω s := by
  intro r T v seenRow membership h e
  obtain ⟨k,x,_,q⟩ := covered ok h e seenRow (faces _ _ membership h)
  exact handled k x r q T v membership h e

end
end T31.Search.Packed.Wild
