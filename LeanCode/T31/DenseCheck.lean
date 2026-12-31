module
public import T31.Naturals
meta import T31Reader
@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 22000
loadTable31 "DenseCheck.bin"
noncomputable section
namespace Cert
local infixl:65 " +! " => Nat.add
local infixl:65 " -! " => Nat.sub
local infixl:70 " *! " => Nat.mul
local infixl:70 " /! " => Nat.div
local infixl:60 " ≤! " => Nat.ble
local infixl:60 " =! " => Nat.beq

noncomputable def radDense (l : Nat) : Nat :=
  bif Nat.beq l 0 then Denseq0 else
  bif Nat.beq l 1 then Denseq1 else
  bif Nat.beq l 2 then Denseq2 else
  bif Nat.beq l 3 then Denseq3 else
  bif Nat.beq l 4 then Denseq4 else
  bif Nat.beq l 5 then Denseq5 else
  bif Nat.beq l 6 then Denseq6 else
  bif Nat.beq l 7 then Denseq7 else
  bif Nat.beq l 8 then Denseq8 else
  bif Nat.beq l 9 then Denseq9 else
  bif Nat.beq l 10 then Denseq10 else
  bif Nat.beq l 11 then Denseq11 else
  bif Nat.beq l 12 then Denseq12 else
  bif Nat.beq l 13 then Denseq13 else
  bif Nat.beq l 14 then Denseq14 else
  bif Nat.beq l 15 then Denseq15 else
  bif Nat.beq l 16 then Denseq16 else
  bif Nat.beq l 17 then Denseq17 else
  bif Nat.beq l 18 then Denseq18 else
  bif Nat.beq l 19 then Denseq19 else
  bif Nat.beq l 20 then Denseq20 else
  bif Nat.beq l 21 then Denseq21 else
  bif Nat.beq l 22 then Denseq22 else
  bif Nat.beq l 23 then Denseq23 else
  0

noncomputable def onesDense : Nat := (Nat.pred (Nat.pow 2 (96 *! 4593))) /! Nat.pred (Nat.pow 2 96)
noncomputable def tailsDense (d : Data) : Nat :=
  unit *! Denseq24 +! Denseq7 *! at40 d.tail 0 +! Denseq8 *! at40 d.tail 1 +! Denseq9 *! at40 d.tail 2 +! Denseq10 *! at40 d.tail 3 +! Denseq11 *! at40 d.tail 4 +! Denseq12 *! at40 d.tail 5 +! Denseq13 *! at40 d.tail 6 +! Denseq14 *! at40 d.tail 7 +! Denseq15 *! at40 d.tail 8 +! Denseq16 *! at40 d.tail 9 +! Denseq17 *! at40 d.tail 10 +! Denseq18 *! at40 d.tail 11 +! Denseq19 *! at40 d.tail 12 +! Denseq20 *! at40 d.tail 13 +! Denseq21 *! at40 d.tail 14 +! Denseq22 *! at40 d.tail 15 +! Denseq23 *! at40 d.tail 16
noncomputable def rowDense (u v : Nat) : Nat :=
  v +! Denseq0 *! at40 u 0 +! Denseq1 *! at40 u 1 +! Denseq2 *! at40 u 2 +! Denseq3 *! at40 u 3 +! Denseq4 *! at40 u 4 +! Denseq5 *! at40 u 5 +! Denseq6 *! at40 u 6
noncomputable def outerDense (d : Data) :=
  bindN onesDense fun o => bindN (Nat.shiftLeft o 95) fun top =>
  bindN (tailsDense d) fun tl => bindN (norm d) fun norm0 =>
  every (fun j => every (fun i => bindN (pid i j) fun q => bindN (role d q) fun r =>
    bif isEdge r then true else
    bindN (Nat.shiftRight d.M (q *! 280)) fun u =>
    bindN (4 *! unit *! (norm0 +! sigma (at40 u) 7)) fun amt =>
    bindN (rowDense u tl) fun p =>
    bif r ≤! 1 then valid o top (p +! (bif r =! 1 then Nat.mod (Nat.shiftLeft o 92) (Nat.shiftLeft 1 (96 *! 788)) else 0))
        (amt +! at40 d.A (q *! d.k) *! unit)
    else every (fun k => valid o top (p +! Denseq25 *! at40 d.m ((r -! 128) *! d.k +! k))
          (amt +! at40 d.A (q *! d.k +! k) *! unit)) d.k) j) 31

def denseCosts (i : Nat) : Nat := atN (bif Nat.testBit i 12 then (bif Nat.testBit i 8 then (bif Nat.testBit i 7 then (bif Nat.testBit i 6 then (bif Nat.testBit i 5 then DenseIv143 else DenseIv142) else (bif Nat.testBit i 5 then DenseIv141 else DenseIv140)) else (bif Nat.testBit i 6 then (bif Nat.testBit i 5 then DenseIv139 else DenseIv138) else (bif Nat.testBit i 5 then DenseIv137 else DenseIv136))) else (bif Nat.testBit i 7 then (bif Nat.testBit i 6 then (bif Nat.testBit i 5 then DenseIv135 else DenseIv134) else (bif Nat.testBit i 5 then DenseIv133 else DenseIv132)) else (bif Nat.testBit i 6 then (bif Nat.testBit i 5 then DenseIv131 else DenseIv130) else (bif Nat.testBit i 5 then DenseIv129 else DenseIv128)))) else (bif Nat.testBit i 11 then (bif Nat.testBit i 10 then (bif Nat.testBit i 9 then (bif Nat.testBit i 8 then (bif Nat.testBit i 7 then (bif Nat.testBit i 6 then (bif Nat.testBit i 5 then DenseIv127 else DenseIv126) else (bif Nat.testBit i 5 then DenseIv125 else DenseIv124)) else (bif Nat.testBit i 6 then (bif Nat.testBit i 5 then DenseIv123 else DenseIv122) else (bif Nat.testBit i 5 then DenseIv121 else DenseIv120))) else (bif Nat.testBit i 7 then (bif Nat.testBit i 6 then (bif Nat.testBit i 5 then DenseIv119 else DenseIv118) else (bif Nat.testBit i 5 then DenseIv117 else DenseIv116)) else (bif Nat.testBit i 6 then (bif Nat.testBit i 5 then DenseIv115 else DenseIv114) else (bif Nat.testBit i 5 then DenseIv113 else DenseIv112)))) else (bif Nat.testBit i 8 then (bif Nat.testBit i 7 then (bif Nat.testBit i 6 then (bif Nat.testBit i 5 then DenseIv111 else DenseIv110) else (bif Nat.testBit i 5 then DenseIv109 else DenseIv108)) else (bif Nat.testBit i 6 then (bif Nat.testBit i 5 then DenseIv107 else DenseIv106) else (bif Nat.testBit i 5 then DenseIv105 else DenseIv104))) else (bif Nat.testBit i 7 then (bif Nat.testBit i 6 then (bif Nat.testBit i 5 then DenseIv103 else DenseIv102) else (bif Nat.testBit i 5 then DenseIv101 else DenseIv100)) else (bif Nat.testBit i 6 then (bif Nat.testBit i 5 then DenseIv99 else DenseIv98) else (bif Nat.testBit i 5 then DenseIv97 else DenseIv96))))) else (bif Nat.testBit i 9 then (bif Nat.testBit i 8 then (bif Nat.testBit i 7 then (bif Nat.testBit i 6 then (bif Nat.testBit i 5 then DenseIv95 else DenseIv94) else (bif Nat.testBit i 5 then DenseIv93 else DenseIv92)) else (bif Nat.testBit i 6 then (bif Nat.testBit i 5 then DenseIv91 else DenseIv90) else (bif Nat.testBit i 5 then DenseIv89 else DenseIv88))) else (bif Nat.testBit i 7 then (bif Nat.testBit i 6 then (bif Nat.testBit i 5 then DenseIv87 else DenseIv86) else (bif Nat.testBit i 5 then DenseIv85 else DenseIv84)) else (bif Nat.testBit i 6 then (bif Nat.testBit i 5 then DenseIv83 else DenseIv82) else (bif Nat.testBit i 5 then DenseIv81 else DenseIv80)))) else (bif Nat.testBit i 8 then (bif Nat.testBit i 7 then (bif Nat.testBit i 6 then (bif Nat.testBit i 5 then DenseIv79 else DenseIv78) else (bif Nat.testBit i 5 then DenseIv77 else DenseIv76)) else (bif Nat.testBit i 6 then (bif Nat.testBit i 5 then DenseIv75 else DenseIv74) else (bif Nat.testBit i 5 then DenseIv73 else DenseIv72))) else (bif Nat.testBit i 7 then (bif Nat.testBit i 6 then (bif Nat.testBit i 5 then DenseIv71 else DenseIv70) else (bif Nat.testBit i 5 then DenseIv69 else DenseIv68)) else (bif Nat.testBit i 6 then (bif Nat.testBit i 5 then DenseIv67 else DenseIv66) else (bif Nat.testBit i 5 then DenseIv65 else DenseIv64)))))) else (bif Nat.testBit i 10 then (bif Nat.testBit i 9 then (bif Nat.testBit i 8 then (bif Nat.testBit i 7 then (bif Nat.testBit i 6 then (bif Nat.testBit i 5 then DenseIv63 else DenseIv62) else (bif Nat.testBit i 5 then DenseIv61 else DenseIv60)) else (bif Nat.testBit i 6 then (bif Nat.testBit i 5 then DenseIv59 else DenseIv58) else (bif Nat.testBit i 5 then DenseIv57 else DenseIv56))) else (bif Nat.testBit i 7 then (bif Nat.testBit i 6 then (bif Nat.testBit i 5 then DenseIv55 else DenseIv54) else (bif Nat.testBit i 5 then DenseIv53 else DenseIv52)) else (bif Nat.testBit i 6 then (bif Nat.testBit i 5 then DenseIv51 else DenseIv50) else (bif Nat.testBit i 5 then DenseIv49 else DenseIv48)))) else (bif Nat.testBit i 8 then (bif Nat.testBit i 7 then (bif Nat.testBit i 6 then (bif Nat.testBit i 5 then DenseIv47 else DenseIv46) else (bif Nat.testBit i 5 then DenseIv45 else DenseIv44)) else (bif Nat.testBit i 6 then (bif Nat.testBit i 5 then DenseIv43 else DenseIv42) else (bif Nat.testBit i 5 then DenseIv41 else DenseIv40))) else (bif Nat.testBit i 7 then (bif Nat.testBit i 6 then (bif Nat.testBit i 5 then DenseIv39 else DenseIv38) else (bif Nat.testBit i 5 then DenseIv37 else DenseIv36)) else (bif Nat.testBit i 6 then (bif Nat.testBit i 5 then DenseIv35 else DenseIv34) else (bif Nat.testBit i 5 then DenseIv33 else DenseIv32))))) else (bif Nat.testBit i 9 then (bif Nat.testBit i 8 then (bif Nat.testBit i 7 then (bif Nat.testBit i 6 then (bif Nat.testBit i 5 then DenseIv31 else DenseIv30) else (bif Nat.testBit i 5 then DenseIv29 else DenseIv28)) else (bif Nat.testBit i 6 then (bif Nat.testBit i 5 then DenseIv27 else DenseIv26) else (bif Nat.testBit i 5 then DenseIv25 else DenseIv24))) else (bif Nat.testBit i 7 then (bif Nat.testBit i 6 then (bif Nat.testBit i 5 then DenseIv23 else DenseIv22) else (bif Nat.testBit i 5 then DenseIv21 else DenseIv20)) else (bif Nat.testBit i 6 then (bif Nat.testBit i 5 then DenseIv19 else DenseIv18) else (bif Nat.testBit i 5 then DenseIv17 else DenseIv16)))) else (bif Nat.testBit i 8 then (bif Nat.testBit i 7 then (bif Nat.testBit i 6 then (bif Nat.testBit i 5 then DenseIv15 else DenseIv14) else (bif Nat.testBit i 5 then DenseIv13 else DenseIv12)) else (bif Nat.testBit i 6 then (bif Nat.testBit i 5 then DenseIv11 else DenseIv10) else (bif Nat.testBit i 5 then DenseIv9 else DenseIv8))) else (bif Nat.testBit i 7 then (bif Nat.testBit i 6 then (bif Nat.testBit i 5 then DenseIv7 else DenseIv6) else (bif Nat.testBit i 5 then DenseIv5 else DenseIv4)) else (bif Nat.testBit i 6 then (bif Nat.testBit i 5 then DenseIv3 else DenseIv2) else (bif Nat.testBit i 5 then DenseIv1 else DenseIv0)))))))) 960 (i%32)
namespace Z
def amountDense (i j : Nat) := at40 (denseCosts i) j
def chargeDense (i j : Nat) := min (amountDense i j) (min (amountDense (i -! 1) j) (amountDense (min (i +! 1) 4592) j))
def drDense (i j : Nat) (d p q a b : Nat) :=
  (atN (radDense j) 96 i +! 2 *! amountDense i j) *! d +! 2 *! unit *! p ≤!
      4 *! unit *! d +! 2 *! unit *! q &&
  (b *! 3072 +! cap (j +! 1) *! d) *! unit ≤!
     a *! 3072 *! unit +! 3072 *! 16000000 *! 128000000 *! chargeDense i j *! d
def sampleDense (i : Nat) :=
  bindN (3408 +! i) fun r =>
  (atN Denseq24 96 i +! 3125) *! r ≤! 4000 *! unit &&
  (atN Denseq25 96 i +! 1563) *! 16000000 ≤! r *! r *! unit &&
  every (fun j => compute 4000 r (j +! 1) (drDense i j)) 24

end Z
end Cert
end
