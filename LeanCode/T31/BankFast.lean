module
public import T31.B4
public import T31.NetBox4
@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Cert.Fast4
noncomputable section
abbrev Row := Nat → Nat
def get (w x i : Nat) := atN x w i
abbrev Slice (f : Row) (i : Nat) : Row := fun k => get 128 (f k) i
def head4 (hdr r : Nat) := get 144 hdr r
def top (a b c : SideBox) :=
  minN (big+unit) (minN (Cert.gram a b c).h (minN (Cert.gram b c a).h (Cert.gram c a b).h))
def over (t : Tables) (a : Nat) :=
  Nat.blt 85200000000 (at40 (t.mesh (atN a 12 0)) 0)
def outside (t : Tables) (a b c : Nat) := over t a && over t b && over t c

def gMin (a b c : SideBox) :=
  maxN (Cert.gram a b c).l (maxN (Cert.gram b c a).l (Cert.gram c a b).l)
def gMeet (a b c : SideBox) : I := ⟨gMin a b c,top a b c⟩

def aboveI (a : I) := Nat.blt big a.l
def iq (a : SideBox) := Cert.mulI a.r (subI uno (quarter a.x))
def ia (a : SideBox) := Cert.addI uno a.t
def ib (a : SideBox) := Cert.mulI a.x a.r
def ip (a b : SideBox) := Cert.mulI a.r b.r
def safeD (a b c : SideBox) :=
  aboveI (iq a) && aboveI (ia a) && aboveI (ib a) && aboveI (ip b c)

def gI (a b c : SideBox) := g1iv a b c (inverse (ip b c))
def cosI (a b c : SideBox) := divI (mulI (subI (Cert.addI b.x c.x) a.x) (inverse (ip b c)))
def d1I (a b c : SideBox) (D : I) := mulI (mulI a.r (cof a b c)) (inverse D)
def d2I (a b c : SideBox) (D g : I) :=
  mulI (subI (subI (cof a b c) a.x) (mulI (mulI a.x (square (cof a b c))) (inverse g))) (inverse D)

def qT (a b c : SideBox) (g : I) := mulI (mulI a.r (cof a b c)) (inverse g)
def qB (a : SideBox) := subI uno (quarter (mulI a.x (cst 300000000000)))
def qF (a : SideBox) := mulI (qB a) (inverse (iq a))
def qP (a b c : SideBox) := negI (mulI (cof c a b) (inverse (iq a)))
def qI (a b c : SideBox) (g : I) := subI uno (mulI a.r (qT a b c g))
def qJ (a b c : SideBox) (g : I) :=
   subI (subI (negI (mulI (mulI a.r b.t) (inverse (iq a)))) (mulI (qP a b c) (qF a)))
     (mulI (qP a b c) (qT a b c g))
def qL (a b c : SideBox) :=
  subI uno (mulI (mulI (mulI (Cert.addI b.t c.t) (Cert.addI (ia a) a.x)) (inverse (ia a))) (inverse (ia a)))
def qM (a b c : SideBox) :=
  let v := subI (subI (ia a) b.t) c.t
  minN (negI (mulI v (cof a b c))).h (quarter (square (mulI (subI uno b.t) (subI uno c.t)))).h
def qCap (a b c : SideBox) (g : I) :=
  Cert.addI (qL a b c) (mulI (mulI (mulI a.x (cst (qM a b c-big))) (inverse (ia a))) (inverse g))
def qS (a b c : SideBox) (g : I) :=
  minN (Cert.addI (Cert.addI (qI a b c g) (qJ a b c g)) (qJ a c b g)).h (qCap a b c g).h

def sraw (n : Nat) : Int := (n:Int)-big

def up4 (m d n : Nat) (x : Int) :=
  Nat.ble (Nat.add (Nat.mul x.toNat m) (Nat.mul ctr d)) (Nat.add (Nat.mul (-x).toNat m) (Nat.mul n d))
def precise4 (m d n : Nat) (x : Int) :=
  up4 m d n x && Nat.ble (Nat.add (Nat.mul (-x).toNat m) (Nat.mul n d)) (Nat.add (Nat.mul x.toNat m) (Nat.mul (Nat.add ctr 1) d))
def env4 (m d : Nat) (f : Row) (k : Nat) (l h : Int) :=
  up4 m d (f k) h && up4 m d (f (k+1)) (-l)
def part4 (m d : Nat) (f : Row) (k : Nat) (x : Int) :=
  precise4 m d (f k) (max x 0) && precise4 m d (f (k+1)) (min x 0)

def enc4 (m d : Nat) (f : Row) (k : Nat) (x : I) := env4 m d f k (sraw x.l) (sraw x.h)
def oneE4 (m d : Nat) (f : Row) (k : Nat) := env4 m d f k unit unit

def amp (a : SideBox) := 2^46*width2 a
def denC := 2*unit*unit
def denD (v : Nat) := 2*unit*(v-big)

def rateM (l h s : Nat) := 2^46*((s-l)*(h-s))
def rateN (l h : Nat) := (h-l)*unit*unit
def clipPos (x : I) := I.mk (maxN x.l big) (maxN x.h big)
def clipNeg (x : I) := I.mk (minN x.l big) (minN x.h big)
def checkJump (f : Row) (k l h s : Nat) (cs tj tk D : I) :=
  let m := rateM l h s
  let d := rateN l h
  oneE4 m d f k && enc4 m d f (k+2) (clipPos cs) && enc4 m d f (k+4) (clipNeg cs) &&
     enc4 m d f (k+6) tj && enc4 m d f (k+8) tk && enc4 m d f (k+10) D
def checkKnots (d : Data) (f : Row) (a b c : SideBox) (D : I) :=
  every (fun j => bindN (big+at40 d.kn (j+1)) fun s =>
    Nat.ble s a.r.l || Nat.ble a.r.h s ||
      checkJump f (41+12*j) a.r.l a.r.h s (cosI a b c) b.t c.t D) (d.k-1-1)

def checkAngles (m d : Nat) (f : Row) (k : Nat) (S : Nat) (q x y : I) :=
   up4 m d (f k) (sraw S) && enc4 m d f (k+1) q && enc4 m d f (k+3) x &&
     enc4 m d f (k+5) y
def angleCost (a b c : SideBox) (g : I) (f : Row) (k D : Nat) :=
   checkAngles (amp a) (denD D) f k (qS a b c g) (qI a b c g) (qJ a b c g) (qJ a c b g)

def goodRow (d : Data) (a b c : SideBox) (g D : I) (f : Row) :=
  let m := amp a
  let i := gI a b c
  let v := d1I a b c D
  let w := d2I a b c D g
  safeD a b c && Nat.ble (qM a b c-big) (10^18) &&
    oneE4 m denC f 1 && enc4 m denC f 3 (inverse (ip b c)) &&
    part4 m denC f 5 (sraw i.l) && part4 m denC f 7 (-(sraw i.l)) &&
    part4 m denC f 9 (sraw i.h) && part4 m denC f 11 (-(sraw i.h)) &&
    angleCost a b c g f 13 D.l && angleCost a b c g f 20 D.h &&
    enc4 m denC f 27 b.t && enc4 m denC f 29 c.t && enc4 m denC f 31 D &&
    part4 m denC f 33 (2*sraw v.l) && part4 m denC f 35 (2*sraw v.h) &&
    part4 m denC f 37 (sraw w.l) && part4 m denC f 39 (sraw w.h) && checkKnots d f a b c D

def inBound (a : SideBox) :=
  Nat.ble (big+51900000000) a.r.l && Nat.ble a.r.h (big+106230000000)
def cellValid (d : Data) (a b c : SideBox) (D : I) (x y z : Row) :=
  let g := gMeet a b c
  inBound a && inBound b && inBound c && Nat.blt (big+100000000) (gMin a b c) &&
    rootOK g D && goodRow d a b c g D x && goodRow d b c a g D y && goodRow d c a b g D z

abbrev Account := Nat → Nat
def column (v k : Nat) : Row := fun i => atN v 64 (Nat.add (Nat.mul 293 k) i)
def basePage (q : B4.Pack) (w v : Nat) :=
  let a := atN w 24 0
  let b := atN w 24 1
  let c := atN w 24 2
  let t := q.r.t
  outside t a b c ||
   (boxOK q.r.d t.mesh t.axes w && (w.testBit 72 ||
    (Nat.beq (column v 0 0) a && Nat.beq (column v 1 0) b && Nat.beq (column v 2 0) c &&
     cellValid q.r.d (cellAt t.mesh a) (cellAt t.mesh b) (cellAt t.mesh c)
       (fromTab (t.axes (atN (w >>> 136) 16 0)) 7) (column v 0) (column v 1) (column v 2))))
def bankItem (q : B4.Pack) (g : Account) (i : Nat) :=
  bindN (q.r.t.box i) fun w => bindN (g i) fun v => basePage q w v
def sameAt (x y : Row) (k n : Nat) :=
  every (fun j => Nat.beq (x (Nat.add k j)) (y (Nat.add k j))) n
def sameAxis (d : Data) (a : SideBox) (x y : Row) :=
  sameAt x y 0 41 &&
    every (fun j => bindN (Nat.add big (at40 d.kn (Nat.add j 1))) fun s =>
    Nat.ble s a.r.l || Nat.ble a.r.h s || sameAt x y (Nat.add 41 (Nat.mul 12 j)) 12) (Nat.sub (Nat.sub d.k 1) 1)
def cross (q : B4.Pack) (p : SGrid) (j w h v : Nat) :=
  let a := atN w 24 0
  let b := atN w 24 1
  let c := atN w 24 2
  let m := q.r.t.mesh
  Nat.beq (get 136 w 0) (get 136 h 0) && (w.testBit 72 ||
    (sameAxis q.r.d (cellAt m a) (Slice p.a j) (column v 0) &&
     sameAxis q.r.d (cellAt m b) (Slice p.b j) (column v 1) &&
     sameAxis q.r.d (cellAt m c) (Slice p.c j) (column v 2)))
def debitPage (q : B4.Pack) (g : Account) (n : Nat) (f : Cert.Face) (x : B4.Extra) (j : Nat) :=
  bindN (atN (at40 f.cp.it j) 16 0) fun i => Nat.blt i n &&
    bindN (q.r.t.box i) fun w => bindN (g i) fun v => cross q x.g j w (head4 x.hdr j) v
def debitAll (q : B4.Pack) (g : Account) (n : Nat) (f : Cert.Face) (x : B4.Extra) :=
  every (debitPage q g n f x) f.cp.nl

def segment (f : Nat → Bool) (k n : Nat) :=
  every (fun i => bindN (Nat.add k i) f) n

end
end Cert.Fast4
