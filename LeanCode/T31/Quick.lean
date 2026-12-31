module
public import T31.Plain
/-! Stream each rotation into the ordinary total. The number of faces
used in the price offset follows from Euler and Realizes.tiles. -/
@[expose] public section
namespace T31.Labels.Plain

def stars (p : Table) (c : Cert) (v y : Nat) : Nat → Nat → Nat → Nat
  | 0,_,_ => 0
  | n+1,x,l =>
    let z := bif n == 0 then y else l%256-97
    let tail := stars p c v y n z (l >>> 8)
    bif Nat.blt v x && Nat.blt v z then charge p c ⟨v,x,z⟩ + tail else tail

def gather (p : Table) (c : Cert) : Nat → Nat → Nat → Nat
  | 0,_,_ => 0
  | n+1,v,s =>
    let d := s % 256 - 65
    let x := (s >>> 8) % 256 - 97
    stars p c v x d x (s >>> 16) + gather p c n (v+1) (s >>> (8*(d+1)))

def quick (p : Table) (c : Cert) :=
  decide (62831853072 * Int.ofNat (wage (guide p c) 31) <
    p.base*10000000000 + (Int.ofNat (gather p c 31 0 c.code) - Int.ofNat (58 * (offset*10000000000))))
end T31.Labels.Plain
