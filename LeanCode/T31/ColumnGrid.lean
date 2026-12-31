module
public import T31.ColumnPay

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane
open Cert Finset
noncomputable section

def coordAt (g : QBGrid) (i : ℕ) := Cert.branch g.g.x0 g.g.x1 g.g.x2 i
def plusAt (g : QBGrid) (i : ℕ) := Cert.branch g.g.p0 g.g.p1 g.g.p2 i
def minusAt (g : QBGrid) (i : ℕ) := Cert.branch g.g.m0 g.g.m1 g.g.m2 i
def lowA (g : QBGrid) (i : ℕ) := Cert.branch g.u g.p g.x i
def highA (g : QBGrid) (i : ℕ) := Cert.branch g.v g.q g.y i
def lowB (g : QBGrid) (i : ℕ) := Cert.branch g.p g.x g.u i
def highB (g : QBGrid) (i : ℕ) := Cert.branch g.q g.y g.v i

structure GeoColumns (g : QBGrid) : Prop where
  ones : g.g.o = rep 168 g.g.n
  coords : ∀ i, i<3 → Sized g.g.n 16 (coordAt g i)
  keys : Sized g.g.n 104 g.g.keys
  h0 : Sized g.g.n 40 g.g.h0
  h1 : Sized g.g.n 40 g.g.h1
  h2 : Sized g.g.n 40 g.g.h2
  pos : ∀ i, i<3 → Numerals g.g.n (plusAt g i)
  neg : ∀ i, i<3 → Numerals g.g.n (minusAt g i)
  al : ∀ i, i<3 → Numerals g.g.n (lowA g i)
  ah : ∀ i, i<3 → Numerals g.g.n (highA g i)
  bl : ∀ i, i<3 → Numerals g.g.n (lowB g i)
  bh : ∀ i, i<3 → Numerals g.g.n (highB g i)
  dl : Numerals g.g.n g.l
  dh : Numerals g.g.n g.h

def chargeAt (g : QBGrid) (p i r : ℕ) :=
  payAt p (plusAt g i) (minusAt g i) (lowA g i) (highA g i) (lowB g i) (highB g i) g.l g.h r

theorem charge_small {g : QBGrid} (a : GeoColumns g) {i r : ℕ} (p : ℕ) (u : i<3)
    (b : r<g.g.n) : chargeAt g p i r < 2^99 :=
  pay_small p ((a.pos _ u).2 _ b) ((a.neg _ u).2 _ b) ((a.al _ u).2 _ b) ((a.ah _ u).2 _ b)
    ((a.bl _ u).2 _ b) ((a.bh _ u).2 _ b) (a.dl.2 _ b) (a.dh.2 _ b)

def axisN (row : ℕ) := atN row 2 6
def keyN (row : ℕ) := atN row 12 0
def hitN (g : QBGrid) (row r : ℕ) :=
  read168 (coordAt g (axisN row)) r = keyN row
instance (g : QBGrid) (row r : ℕ) : Decidable (hitN g row r) := by unfold hitN; infer_instance
def costN (g : QBGrid) (row r : ℕ) := chargeAt g (row >>> 16) (axisN row) r
def termN (g : QBGrid) (row r : ℕ) :=
  if hitN g row r then stamp (axisN row)+costN g row r else 0

theorem stamp_le {i : ℕ} (u : i<3) : stamp i ≤ 2^144 :=
  Nat.pow_le_pow_right (by decide) (by omega)

local infixl:65 " +! " => Nat.add
local infixl:65 " -! " => Nat.sub
local infixl:70 " *! " => Nat.mul
local infixl:70 " /! " => Nat.div
local infixl:60 " ≤! " => Nat.ble
local infixl:60 " =! " => Nat.beq
noncomputable def multiK (S : ℕ → ℕ → ℕ → ℕ → ℕ) (X : ℕ → ℕ → ℕ → ℕ) (t : QBGrid) (row : Nat) :=
  let g := t.g
  forceN (atN row 2 6) fun i => forceN (Nat.shiftRight row 16) fun p =>
  forceN (X g.o (Cert.branch g.x0 g.x1 g.x2 i) (atN row 12 0)) fun m =>
  forceN (bits m 168) fun mask =>
  forceN (g.o *! (Nat.shiftLeft 1 (120 +! 12 *! i) +! (ctr +! U -! at56 p 0) *! unit) +!
    (Cert.branch g.p0 g.p1 g.p2 i *! at56 p 2) -! (Cert.branch g.m0 g.m1 g.m2 i *! at56 p 1)) fun a =>
  forceN (S a (at56 p 3) (Cert.branch t.u t.p t.x i) (Cert.branch t.v t.q t.y i)) fun b =>
  forceN (S b (at56 p 4) (Cert.branch t.p t.x t.u i) (Cert.branch t.q t.y t.v i)) fun c =>
  Nat.land mask (S c (at56 p 5) t.l t.h)

theorem m_eq (g : QBGrid) (r : ℕ) : multiTerm g r = multiK signedTerm selectX g r := rfl
theorem m_expand (S : ℕ → ℕ → ℕ → ℕ → ℕ) (X : ℕ → ℕ → ℕ → ℕ) (g : QBGrid) (row : ℕ) :
    let i := axisN row
    let p := row >>> 16
    multiK S X g row =
      bits (X g.g.o (coordAt g i) (keyN row)) 168 &&&
        S (S (S (g.g.o*(stamp i+(ctr+U-at56 p 0)*unit) + plusAt g i*at56 p 2 - minusAt g i*at56 p 1)
      (at56 p 3) (lowA g i) (highA g i)) (at56 p 4) (lowB g i) (highB g i)) (at56 p 5) g.l g.h := by
  intro i p
  rw [show stamp i = (1:ℕ) <<< (120+12*i) by rw [stamp,Nat.shiftLeft_eq,one_mul]]
  unfold multiK
  rw [show forceN = (fun x f => f x) from funext (fun x => funext (force_id x))]
  rfl

theorem term_eqn {g : QBGrid} (a : GeoColumns g) {row : ℕ} (h : axisN row<3) :
    multiTerm g row = pack 168 g.g.n (termN g row) := by
  let i := axisN row
  let p := row >>> 16
  have expand : multiTerm g row =
      bits (selectX (rep 168 g.g.n) (coordAt g i) (keyN row)) 168 &&&
        fullWord g.g.n (stamp i) p (plusAt g i) (minusAt g i) (lowA g i) (highA g i)
         (lowB g i) (highB g i) g.l g.h := by
    unfold fullWord
    rw [← a.ones]
    exact (m_eq g row).trans (m_expand signedTerm selectX g row)
  have z : keyN row < 2^16 := lt_of_lt_of_le (get_lt 12 row 0) (by decide)
  have ex := match_key (a.coords i h).2 z
  rw [pack_get (a.coords i h).1] at ex
  have small : Fits 168 g.g.n (fun r => stamp i+chargeAt g p i r) := by
    intro r hr
    have := charge_small a p h hr
    have := stamp_le h
    dsimp only [i]
    omega
  rw [expand,ex,pack_full p (stamp i) (a.pos i h) (a.neg i h) (a.al i h) (a.ah i h)
    (a.bl i h) (a.bh i h) a.dl a.dh,Nat.and_comm]
  unfold chargeAt at small
  rw [bits_pick le_rfl small]
  apply pack_eq
  intro r _
  simp [termN,hitN,costN,i,p,read168,chargeAt]

end
end T31.One.Lane
