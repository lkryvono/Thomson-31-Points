module
meta import T31Reader
public import T31.OptEdges

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 1100000
set_option maxRecDepth 8192
namespace T31.Search.Packed.Wild
noncomputable section

-- Index k includes the paid rows. The witness may leave them blank.
def qWord (a : Advice) (code x : Nat) := readNat code (32*a.cuts*x) (32*a.cuts)
def qDiff (a : Advice) (s : Run31) (code : Nat) :=
  union 31 fun x => qWord a code x ^^^ rows (moved a s) x
def checkRows (m : Method) (a : Advice) (s : Run31) (out : Nat → Nat) (code : Nat) :=
  seen (fun j => pad (windowLg m a) (qDiff a s code >>> (32*(j*span m a))) &&&
    sp (2*span m a) (out j) 0) (pieces m a)

def QSub (a : Advice) (code k : Nat) (T : Target) : Prop :=
  ∀ x y, x<31 → y<31 → bit (qWord a code x) k y=true → T.adj x y

variable {T : Target} {v : View} {k x y code : Nat}
    {m : Method} {t : Tables31} {Ω : Family} {a : Advice} {s : Run31} {out : Nat → Nat}

theorem qExact (ok : payExcept m t a s out=0) (q : checkRows m a s out code=0)
    (exit : ExitAt m a out k) (hx : x<31) (hy : y<32) :
    bit (qWord a code x) k y=bit (rows (moved a s) x) k y := by
  let w := span m a
  let i := k%w
  let j := k/w
  have pos : 0<w := Nat.two_pow_pos _
  have lt : i<w := Nat.mod_lt _ pos
  have width : a.cuts≤pieces m a*span m a := Nat.le_of_sub_eq_zero (rightZero (leftZero ok))
  have jl : j<pieces m a := (Nat.div_lt_iff_lt_mul pos).mpr (Nat.lt_of_lt_of_le exit.1 width)
  have both : j*w+i=k := by dsimp only [j,i];rw [Nat.mul_comm];exact Nat.div_add_mod _ _
  have clear := seenNone q jl
  have eq : bit (qDiff a s code) k y ≠ true := by
    intro bad
    have raised : bit (pad (windowLg m a) (qDiff a s code >>> (32*(j*w)))) (2*i) y=true := by
      rw [←laneBit _ _ hy,padEven lt,laneBit _ _ hy,bit,Nat.testBit_shiftRight]
      unfold bit at bad
      rwa [show 32*(j*w)+(32*i+y)=32*k+y by omega]
    have marked : bit (sp (2*w) (out j) 0) (2*i) y=true := by
      rw [sp,sprayed (by omega : 2*i<2*w) hy]
      exact exit.2
    have z := (andBit _ _ _ _).mpr ⟨raised,marked⟩
    change pad (windowLg m a) (qDiff a s code >>> (32*(j*w))) &&& sp (2*w) (out j) 0 = 0 at clear
    rw [clear,bit,Nat.zero_testBit] at z
    contradiction
  apply Classical.byContradiction
  intro ne
  apply eq
  apply (atUnion (by decide : 31≤64) _ _).mpr
  refine ⟨x,hx,?_⟩
  rw [Nat.testBit_xor]
  unfold bit at ne
  cases h₁ : (qWord a code x).testBit (32*k+y) <;>
    cases h₂ : (rows (moved a s) x).testBit (32*k+y) <;> first | decide | exact (ne (h₁.trans h₂.symm)).elim

theorem clearByQ (faces : ∀ T v, Ω T v → Proper T t v → obligation t a T)
    (ok : payExcept m t a s out=0) (q : checkRows m a s out code=0)
    (handled : ∀ k, ExitAt m a out k → ∀ T v, Ω T v → QSub a code k T → False) :
    Star.Cleared t Ω s := by
  apply clearByEdges faces ok
  intro k ex T v mem inc
  apply handled k ex T v mem
  intro x y hx hy dart
  rw [qExact ok q ex hx (by omega)] at dart
  apply inc x y hx hy
  rw [presentAt,dart,Bool.true_or]

end
end T31.Search.Packed.Wild
