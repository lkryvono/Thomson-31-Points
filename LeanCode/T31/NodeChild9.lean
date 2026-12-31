module
public import T31.NodeGrid9
@[expose] public section
namespace T31.Node
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
noncomputable section
def km0 : Nat := 0x3c1e0f078000000000001e0f0783c000000000000f0783c1e000000000000783c1e0f
def kc1 : Nat := 0xcc6633198000000000006633198cc0000000000033198cc6600000000000198cc6633
def kc2 : Nat := 0x154aa552a800000000000aa552a95400000000000552a954aa000000000002a954aa55
def kc3 : Nat := 0xff7f80000ff7f80000007fbfc00007fbfc0000003fdfe00003fdfe0000001feff00001feff
def kc4 : Nat := 0x1fe007f801fe007f80000ff003fc00ff003fc00007f801fe007f801fe00003fc00ff003fc00ff
def kc5 : Nat := 0xff7fbfdfeff7fbfdfe007fbfdfeff7fbfdfeff0000000000000000000000000000000000000000000ff7fbfdfeff7fbfdfe007fbfdfeff7fbfdfeff
def kc6 : Nat := 0x1feff7fbfdfeff7fbfc00000000000000000000007fbfdfeff7fbfdfeff00000000000000000000001feff7fbfdfeff7fbfc00000000000000000000007fbfdfeff7fbfdfeff
local infixl:65 " +' " => Nat.add
local infixl:65 " -' " => Nat.sub
local infixl:70 " *' " => Nat.mul
local infixl:60 " =' " => Nat.beq
local infixl:63 " &' " => Nat.land
local infixl:63 " |' " => Nat.lor
local infixl:75 " <<' " => Nat.shiftLeft
local infixl:75 " >>' " => Nat.shiftRight
def force {α : Type} (v : Nat) (k : Nat → α) : α := Nat.rec (motive := fun _ => α) (k 0) (fun n _ => k n) (Nat.succ v)
def dbl (x a s m m' : Nat) : Nat := force ((x |' (x <<' a)) &' m) fun x => force ((x |' (x <<' s)) &' m') fun x => x |' (x <<' s)
def child (p o : Nat) : Nat := dbl (dbl (dbl ((p >>' o) &' km0) 2 1 kc1 kc2) 18 9 kc3 kc4) 162 81 kc5 kc6

theorem masked {p n m : ℕ} (a : p.testBit n = true) (b : m.testBit n = true) :
    (p &&& m).testBit n = true := by simp [Nat.testBit_and,a,b]

theorem spread {p n s : ℕ} (a : p.testBit n = true) {b : ℕ} (h : b<2) :
    (p ||| (p <<< s)).testBit (n+b*s) = true := by
  interval_cases b
  · simp [Nat.testBit_or,a]
  · simp [Nat.testBit_or,Nat.testBit_shiftLeft,a]

abbrev Allowed (n h s m m' : ℕ) :=
  m.testBit (n+h/2*(2*s)) = true ∧ m'.testBit (n+h*s) = true

theorem spread_three {p n s m m' h a : ℕ} (bit0 : p.testBit n = true) (r : h<4) (q : a<2)
    (t : Allowed n h s m m') :
    (dbl p (2*s) s m m').testBit (n+h*s+a*s) = true := by
  have b := spread (s:=2*s) bit0 (show h/2<2 by omega)
  have c := spread (s:=s) (masked b t.1) (show h%2<2 by omega)
  rw [show n+h/2*(2*s)+h%2*s=n+h*s by
    rw [add_assoc,← Nat.mul_assoc,← add_mul,Nat.mul_comm (h/2),Nat.div_add_mod]] at c
  exact spread (masked c t.2) q

theorem initial : ∀ i j k : Fin 4,
    km0.testBit (81*i.val + 9*j.val + k.val) = true := by decide +kernel
theorem allow1 : ∀ i j k : Fin 4,
    Allowed (81*i.val+9*j.val+k.val) k.val 1 kc1 kc2 := by decide +kernel
theorem allow2 : ∀ (i j : Fin 4) (k : Fin 8),
    Allowed (81*i.val+9*j.val+k.val) j.val 9 kc3 kc4 := by decide +kernel
theorem allow3 : ∀ (i : Fin 4) (j k : Fin 8),
    Allowed (81*i.val+9*j.val+k.val) i.val 81 kc5 kc6 := by decide +kernel

theorem child_ok : Replicate child := by
  intro p i j k a b c hi hj hk ha hb hc old
  let I : Fin 4 := ⟨i%4,by omega⟩
  let J : Fin 4 := ⟨j%4,by omega⟩
  let K : Fin 4 := ⟨k%4,by omega⟩
  let m := oct (i/4) (j/4) (k/4)
  have e : (p >>> m).testBit (81*I.val+9*J.val+K.val) = true := by
    rw [Nat.testBit_shiftRight]
    have u : m + (81*I.val+9*J.val+K.val) = 81*i+9*j+k := by dsimp [m,oct,I,J,K]; omega
    rw [u]
    exact old
  have v := spread_three (masked e (initial I J K)) K.isLt hc (allow1 I J K)
  let W : Fin 8 := ⟨2*K.val+c,by omega⟩
  rw [show 81*I.val+9*J.val+K.val+K.val*1+c*1=81*I.val+9*J.val+W.val by dsimp [W];omega] at v
  have u := spread_three v J.isLt hb (allow2 I J W)
  let V : Fin 8 := ⟨2*J.val+b,by omega⟩
  rw [show 81*I.val+9*J.val+W.val+J.val*9+b*9=81*I.val+9*V.val+W.val by dsimp [V];omega] at u
  have w := spread_three u I.isLt ha (allow3 I V W)
  rw [show 81*I.val+9*V.val+W.val+I.val*81+a*81=81*(2*I.val+a)+9*V.val+W.val by omega] at w
  exact w
end
end T31.Node
