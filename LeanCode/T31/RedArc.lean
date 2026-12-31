module
public import T31.Batch16
meta import T31Reader
@[expose] public section
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
readBook16 "RedArc.bin"
namespace G16.Red
open Speed Lanes
noncomputable def fast0 (x y : Nat) (up : Bool) :=
  let a := Nat.mul x 2048
  let k := Nat.div a y
  let z := Nat.div (Nat.mul (Nat.sub a (Nat.mul k y)) S) (Nat.add (Nat.mul 2048 y) (Nat.mul k x))
  if up then Nat.add (at64 Common16Arctan (2*k+1)) (Nat.add z 1)
  else Nat.add (at64 Common16Arctan (2*k)) (Nat.sub z 1)
noncomputable def fast (x y : Nat) (up : Bool) :=
  if Nat.blt y x then Nat.sub (if up then 15707963268 else 15707963267) (fast0 y x (!up))
  else fast0 x y up
noncomputable def angle (x d u : Nat) :=
  if Nat.ble C x then Nat.sub 15707963267 (fast (Nat.sub x C) d true)
  else Nat.add 15707963267 (fast (Nat.sub C x) (Nat.add u 1) false)
noncomputable def ang (a b c : Fix.Side) (d u n : Nat) :=
  let z := Fix.dot a b c
  z.ok && Nat.ble n (G16.Red.angle z.i.h d u)

def lo (k : Nat) := at64 Common16Prefix (2*k)
def hi (k : Nat) := at64 Common16Prefix (2*k+1)
def l (k : Nat) := at64 Common16Arctan (2*k)
def h (k : Nat) := at64 Common16Arctan (2*k+1)
def den (k : Nat) := 2048^2+k*(k+1)
def upperNum (k : Nat) := 15*2048*(den k)^4+3*2048^5
def negNum (k : Nat) := 5*2048^3*(den k)^2
def bot (k : Nat) := 15*(den k)^5
def step (k : Nat) :=
  Nat.ble (l k*1000000) (lo k) && Nat.ble (hi k) (h k*1000000) &&
  Nat.ble (lo (k+1)*bot k + negNum k*10^16)
    (lo k*bot k + (15*2048*(den k)^4)*10^16) &&
  Nat.ble (hi k*bot k + upperNum k*10^16) (hi (k+1)*bot k + negNum k*10^16)
theorem init0 : lo 0 = 0 ∧ hi 0 = 0 := by decide +kernel
theorem last : l 2048*1000000 ≤ lo 2048 ∧ hi 2048 ≤ h 2048*1000000 := by decide +kernel
private theorem step0 : Trial.All step 0 128 := by unfold Trial.All; decide +kernel
private theorem step128 : Trial.All step 128 128 := by unfold Trial.All; decide +kernel
private theorem upto128 : Trial.All step 0 256 := Trial.All.append (a:=0) (p:=step) (m:=128) (n:=128) step0 step128
private theorem step256 : Trial.All step 256 128 := by unfold Trial.All; decide +kernel
private theorem upto256 : Trial.All step 0 384 := Trial.All.append (a:=0) (p:=step) (m:=128) (n:=256) upto128 step256
private theorem step384 : Trial.All step 384 128 := by unfold Trial.All; decide +kernel
private theorem upto384 : Trial.All step 0 512 := Trial.All.append (a:=0) (p:=step) (m:=128) (n:=384) upto256 step384
private theorem step512 : Trial.All step 512 128 := by unfold Trial.All; decide +kernel
private theorem upto512 : Trial.All step 0 640 := Trial.All.append (a:=0) (p:=step) (m:=128) (n:=512) upto384 step512
private theorem step640 : Trial.All step 640 128 := by unfold Trial.All; decide +kernel
private theorem upto640 : Trial.All step 0 768 := Trial.All.append (a:=0) (p:=step) (m:=128) (n:=640) upto512 step640
private theorem step768 : Trial.All step 768 128 := by unfold Trial.All; decide +kernel
private theorem upto768 : Trial.All step 0 896 := Trial.All.append (a:=0) (p:=step) (m:=128) (n:=768) upto640 step768
private theorem step896 : Trial.All step 896 128 := by unfold Trial.All; decide +kernel
private theorem upto896 : Trial.All step 0 1024 := Trial.All.append (a:=0) (p:=step) (m:=128) (n:=896) upto768 step896
private theorem step1024 : Trial.All step 1024 128 := by unfold Trial.All; decide +kernel
private theorem upto1024 : Trial.All step 0 1152 := Trial.All.append (a:=0) (p:=step) (m:=128) (n:=1024) upto896 step1024
private theorem step1152 : Trial.All step 1152 128 := by unfold Trial.All; decide +kernel
private theorem upto1152 : Trial.All step 0 1280 := Trial.All.append (a:=0) (p:=step) (m:=128) (n:=1152) upto1024 step1152
private theorem step1280 : Trial.All step 1280 128 := by unfold Trial.All; decide +kernel
private theorem upto1280 : Trial.All step 0 1408 := Trial.All.append (a:=0) (p:=step) (m:=128) (n:=1280) upto1152 step1280
private theorem step1408 : Trial.All step 1408 128 := by unfold Trial.All; decide +kernel
private theorem upto1408 : Trial.All step 0 1536 := Trial.All.append (a:=0) (p:=step) (m:=128) (n:=1408) upto1280 step1408
private theorem step1536 : Trial.All step 1536 128 := by unfold Trial.All; decide +kernel
private theorem upto1536 : Trial.All step 0 1664 := Trial.All.append (a:=0) (p:=step) (m:=128) (n:=1536) upto1408 step1536
private theorem step1664 : Trial.All step 1664 128 := by unfold Trial.All; decide +kernel
private theorem upto1664 : Trial.All step 0 1792 := Trial.All.append (a:=0) (p:=step) (m:=128) (n:=1664) upto1536 step1664
private theorem step1792 : Trial.All step 1792 128 := by unfold Trial.All; decide +kernel
private theorem upto1792 : Trial.All step 0 1920 := Trial.All.append (a:=0) (p:=step) (m:=128) (n:=1792) upto1664 step1792
private theorem step1920 : Trial.All step 1920 128 := by unfold Trial.All; decide +kernel
private theorem upto1920 : Trial.All step 0 2048 := Trial.All.append (a:=0) (p:=step) (m:=128) (n:=1920) upto1792 step1920

theorem step_ok (k : Nat) (hk : k<2048) : step k = true := Trial.All.get upto1920 k (Nat.zero_le _) hk
end G16.Red
