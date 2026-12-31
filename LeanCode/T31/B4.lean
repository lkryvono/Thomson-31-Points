module
public import T31.Roll
public import T31.Sp4
public import T31.Receipt

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 0
namespace Cert.B4
local infixl:65 " +! " => Nat.add
local infixl:65 " -! " => Nat.sub
local infixl:70 " *! " => Nat.mul
local infixl:70 " /! " => Nat.div
local infixl:60 " ≤! " => Nat.ble
local infixl:60 " =! " => Nat.beq
-- One interval jet per unoriented edge and span. Reverse direction swaps a,b and negates z.
noncomputable def smooth (d : Data) (dr coef l g r cert flip : Nat) :=
  let a := at40 g 0
  let t := getE d dr l a r (Nat.shiftRight g 80)
  let u := divI t.w.x
  let mr := addI (iod u) (mulI ⟨big +! 4 *! a,big +! 4 *! r⟩ (divI t.w.v))
  let K := (at40 g 1) +! harmonic coef g
  let ok := fun i v => v ≤! unb (lane cert i)
  good12 cert && good12 flip &&
  ok 0 mr.h && ok 1 t.C.k.h && ok 2 t.a.k.h && ok 3 t.b.k.h && ok 4 t.z.k.h && ok 5 K &&
  ok 6 (neg t.z.x.l) && ok 7 t.z.x.h && ok 8 (neg t.z.v.l) && ok 9 t.z.v.h &&
  ok 10 (neg t.a.x.l) && ok 11 (neg t.b.x.l) &&
  (neg t.z.k.l ≤! unb (lane flip 4)) &&
  (atN cert 128 0 =! atN flip 128 0) && (lane cert 5 =! lane flip 5) &&
  (lane cert 2 =! lane flip 3) && (lane cert 3 =! lane flip 2) &&
  (lane cert 6 =! lane flip 7) && (lane cert 7 =! lane flip 6) &&
  (lane cert 8 =! lane flip 9) && (lane cert 9 =! lane flip 8) &&
  (lane cert 10 =! lane flip 11) && (lane cert 11 =! lane flip 10)
noncomputable def audit (d : Data) (t : Tables) (rows : Nat → Nat) (e : Nat) :=
  bindN (2 *! e) fun dr => bindN (coeff d dr) fun c =>
  bindN (rows dr) fun r => bindN (rows (dr +! 1)) fun s =>
    every (fun l => smooth d dr c l (t.span l) (geometry d (l +! 1)) (atN r 768 l) (atN s 768 l)) (d.k -! 1)
noncomputable def slices (d : Data) (t : Tables) (rows : Nat → Nat) (f : Nat) (a : Face) (i : Nat) :=
  bindN (dir d f i) fun dr => bindN (dr /! 2) fun e =>
  bindN (atN a.tp.roots 24 i) fun root =>
  (atN root 12 0 ≤! atN root 12 1) && (atN root 12 1 ≤! 128 *! (d.k -! 1)) &&
  (at40 (t.mesh (atN root 12 0)) 0 ≤! lo d e) && (hi d e ≤! at40 (t.mesh (atN root 12 1)) 0) &&
  (atN a.ep.ss (768 *! (d.k -! 1)) i =! rows dr) &&
  every (fun k => bindN (k +! 1) fun l =>
    bindN (atN a.ep.js 336 (i *! (d.k -! 1) +! l)) fun j =>
    (mkJ j =! atN (jvec a.cp i) 1248 l) && spike4 d dr l (t.mesh (128 *! l)) j) (d.k -! 2)
structure Extra where
  (hdr : Nat) (g : SGrid) (w : Wire)
structure Pack where
  (r : Receipt) (pg : QBGrid) (rows : Nat → Nat) (pages : List Extra)
noncomputable def part (q : Pack) (i : Nat) (a : Face) (x : Extra) :=
  let d := q.r.d
  let t := q.r.t
  (Nat.shiftRight a.tp.roots 72 =! 0) && (x.w.n =! a.cp.nl) &&
  every (slices d t q.rows i a) 3 &&
  every (checkNode d i a.vp t.mesh) a.vp.nn &&
  every (checkProj d i a.cp a.ep t.mesh) a.cp.ns &&
  multiOK d i a.tp a.vp q.pg &&
  parallel4 d i a.tp a.cp a.ep x.hdr x.g && walk4 a.tp x.w
noncomputable def chain (q : Pack) : Nat → List Face → List Extra → Bool
  | i,[],[] => i =! 58
  | i,a::as,x::xs => part q i a x && chain q (i +! 1) as xs
  | _,_,_ => false
noncomputable def start (q : Pack) :=
  headOK q.r && knots q.r.d && every (audit q.r.d q.r.t q.rows) 87
noncomputable def check (q : Pack) :=
  start q && chain q 0 q.r.faces q.pages
theorem consOk {q : Pack} {i : Nat} {a : Face} {as : List Face} {x : Extra} {xs : List Extra}
    (l : part q i a x = true) (r : chain q (i+1) as xs = true) :
    chain q i (a::as) (x::xs) = true := by exact Cert.join l r
end Cert.B4
