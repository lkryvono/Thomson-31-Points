module
public import T31.Close15
meta import T31Reader

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open T31 Speed
namespace Ledger15
noncomputable section
loadWage31 "Ledger15.bin"
noncomputable def signed (a i : ℕ) := (Speed.field a 48 i : ℤ)-4398046511104
open T31.Census Finset
structure Bill where
  key : ℕ
  src : ℕ
  base : ℤ
  B : ℤ
  net : ℤ
  low : ℕ → ℤ
  g : ℕ → ℤ

noncomputable def db (i : ℕ) : Bill :=
 let a := field PaIndex 16 i
 let d := signed (field (bif Nat.blt a 128 then (bif Nat.blt a 64 then (bif Nat.blt a 32 then (bif Nat.blt a 16 then Pa0 else Pa1) else (bif Nat.blt a 48 then Pa2 else Pa3)) else (bif Nat.blt a 96 then (bif Nat.blt a 80 then Pa4 else Pa5) else (bif Nat.blt a 112 then Pa6 else Pa7))) else (bif Nat.blt a 192 then (bif Nat.blt a 160 then (bif Nat.blt a 144 then Pa8 else Pa9) else (bif Nat.blt a 176 then Pa10 else Pa11)) else (bif Nat.blt a 224 then (bif Nat.blt a 208 then Pa12 else Pa13) else (bif Nat.blt a 240 then Pa14 else (bif Nat.blt a 256 then Pa15 else Pa16))))) 720 (a%16))
 ⟨(d 0).toNat,(d 1).toNat,d 2,d 3,d 4,fun j => d (5+j),fun j => d (10+j)⟩

def price (a b c : ℕ) (g : ℕ → ℤ) :=
 (a:ℤ)*g 0 + ((12+b+2*c-2*a:ℕ):ℤ)*g 1 + ((19+a-(2*b+3*c):ℕ):ℤ)*g 2 +
 (b:ℤ)*g 3 + (c:ℤ)*g 4
def bill (k : ℕ) (g : ℕ → ℤ) := price (k%32) (k/32%32) (k/1024) g
def Bill.test (s : Bill) (r : Row) :=
 let d := s.base + 2 * bill r.id s.low + 20*s.B - 2*3855308390000
 decide (s.key=r.id ∧ 0≤d ∧ d<20 ∧ 10*s.net+r.margin=0 ∧
   s.net=s.B - bill r.id s.g ∧ (r.source<2 → s.net=s.B) ∧ r.source≤2 ∧
   (r.id<1024 → s.base=7612915319709) ∧ (1024≤r.id → s.base=7627338256546))
theorem audit : rows.all (fun r => (db r.id).test r) = true := by decide +kernel

end
end Ledger15

-- The local theorem audit includes private lemmas.
