module
public import T31.RawLine
public import T31.Inverses

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane.Fix
open Cert T31.Face
noncomputable section

set_option maxRecDepth 8192
structure Model where
  (B w C a b z : Jet)
def flipJ (b : Bool) (x : Jet) := bif b then Jet.scale (-1) x else x
def twiceJ (a : Jet) := a.add a

def body (b : Bool) (B w m A a v z : Jet) : Model :=
  let mag := (Jet.constant 4).add (((a.mul a).add (v.mul v)).add (z.mul z))
  let C := Jet.scale (1/2) (A.add (Jet.scale (-1) (m.mul mag)))
  let u0 := (twiceJ (m.mul a)).mul denJet
  let u1 := (flipJ b (twiceJ (m.mul v))).mul riJet
  let W := ((flipJ b (twiceJ (twiceJ (m.mul z)))).mul riJet).mul denJet
  ⟨B,w,C,u0.add (Jet.scale (-1) u1),u0.add u1,W⟩

def bare (B w : Jet) : Model :=
  ⟨B,w,Jet.constant 0,Jet.constant 0,Jet.constant 0,Jet.constant 0⟩
def model (d : Data) (dr l : ℕ) :=
  let e := dr/2
  let b := dr.testBit 0
  let B := flipJ b (arc d l (rawB d e))
  let w := arc d l (rawW d d.w e)
  bif linked d e then body b B w (arc d l (rawW d d.m e)) (arc d l (rawW d d.A (opp d e)))
    (arc d l (rawT d e 0)) (arc d l (rawT d e 1)) (arc d l (rawT d e 2))
  else bare B w

def bodyI (b : Bool) (t : ℕ) (B w m A a v z : J) : Exp :=
  let ri := jet t 0
  let den := jet t 6
  let mag := addJ (fixed 400000000000) (addJ (addJ (mulJ a a) (mulJ v v)) (mulJ z z))
  let C := halve (addJ A (sgJ true (mulJ m mag)))
  let u0 := mulJ (dbl (mulJ m a)) den
  let u1 := mulJ (sgJ b (dbl (mulJ m v))) ri
  let W := mulJ (mulJ (sgJ b (dbl (dbl (mulJ m z)))) ri) den
  ⟨B,w,C,addJ u0 (sgJ true u1),addJ u0 u1,W⟩
def bareI (B w : J) : Exp := ⟨B,w,fixed 0,fixed 0,fixed 0,fixed 0⟩
def modelI (d : Data) (dr l x y t : ℕ) :=
  let e := dr/2
  let b := dr.testBit 0
  let B := sgJ b (arcI d l x y (rawB d e))
  let w := arcI d l x y (rawW d d.w e)
  bif linked d e then bodyI b t B w (arcI d l x y (rawW d d.m e)) (arcI d l x y (rawW d d.A (opp d e)))
    (arcI d l x y (rawT d e 0)) (arcI d l x y (rawT d e 1)) (arcI d l x y (rawT d e 2))
  else bareI B w

theorem getE_model (d : Data) (dr l x y t : ℕ) :
    getE d dr l x y t = modelI d dr l x y t := by
  unfold getE
  dsimp only
  rw [show Nat.mul d.k (Nat.div dr 2) = dr/2*d.k from Nat.mul_comm ..]
  rfl

end
end T31.One.Lane.Fix
