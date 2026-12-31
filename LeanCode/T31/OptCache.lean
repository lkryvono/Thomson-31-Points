module
meta import T31Reader
public import T31.OptEnd

@[expose] public section

set_option Elab.async false
set_option maxHeartbeats 1100000
set_option maxRecDepth 8192
namespace T31.Search.Packed.Wild
noncomputable section

-- A binary selector leaves a closed index on every leaf, independent of i.
-- Kernel reduction can then reuse each mask across all 40-bit records.
def select (f : Nat → Nat) (i : Nat) : Nat :=
  (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (f 0) (f 1) (Nat.ble 1 i)) (Bool.rec (f 2) (f 3) (Nat.ble 3 i)) (Nat.ble 2 i)) (Bool.rec (Bool.rec (f 4) (f 5) (Nat.ble 5 i)) (Bool.rec (f 6) (f 7) (Nat.ble 7 i)) (Nat.ble 6 i)) (Nat.ble 4 i)) (Bool.rec (Bool.rec (Bool.rec (f 8) (f 9) (Nat.ble 9 i)) (Bool.rec (f 10) (f 11) (Nat.ble 11 i)) (Nat.ble 10 i)) (Bool.rec (Bool.rec (f 12) (f 13) (Nat.ble 13 i)) (Bool.rec (f 14) (f 15) (Nat.ble 15 i)) (Nat.ble 14 i)) (Nat.ble 12 i)) (Nat.ble 8 i)) (Bool.rec (Bool.rec (Bool.rec (Bool.rec (f 16) (f 17) (Nat.ble 17 i)) (Bool.rec (f 18) (f 19) (Nat.ble 19 i)) (Nat.ble 18 i)) (Bool.rec (Bool.rec (f 20) (f 21) (Nat.ble 21 i)) (Bool.rec (f 22) (f 23) (Nat.ble 23 i)) (Nat.ble 22 i)) (Nat.ble 20 i)) (Bool.rec (Bool.rec (Bool.rec (f 24) (f 25) (Nat.ble 25 i)) (Bool.rec (f 26) (f 27) (Nat.ble 27 i)) (Nat.ble 26 i)) (Bool.rec (Bool.rec (f 28) (f 29) (Nat.ble 29 i)) (Bool.rec (f 30) (f 31) (Nat.ble 31 i)) (Nat.ble 30 i)) (Nat.ble 28 i)) (Nat.ble 24 i)) (Nat.ble 16 i)) (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (f 32) (f 33) (Nat.ble 33 i)) (Bool.rec (f 34) (f 35) (Nat.ble 35 i)) (Nat.ble 34 i)) (Bool.rec (Bool.rec (f 36) (f 37) (Nat.ble 37 i)) (Bool.rec (f 38) (f 39) (Nat.ble 39 i)) (Nat.ble 38 i)) (Nat.ble 36 i)) (Bool.rec (Bool.rec (Bool.rec (f 40) (f 41) (Nat.ble 41 i)) (Bool.rec (f 42) (f 43) (Nat.ble 43 i)) (Nat.ble 42 i)) (Bool.rec (Bool.rec (f 44) (f 45) (Nat.ble 45 i)) (Bool.rec (f 46) (f 47) (Nat.ble 47 i)) (Nat.ble 46 i)) (Nat.ble 44 i)) (Nat.ble 40 i)) (Bool.rec (Bool.rec (Bool.rec (Bool.rec (f 48) (f 49) (Nat.ble 49 i)) (Bool.rec (f 50) (f 51) (Nat.ble 51 i)) (Nat.ble 50 i)) (Bool.rec (Bool.rec (f 52) (f 53) (Nat.ble 53 i)) (Bool.rec (f 54) (f 55) (Nat.ble 55 i)) (Nat.ble 54 i)) (Nat.ble 52 i)) (Bool.rec (Bool.rec (Bool.rec (f 56) (f 57) (Nat.ble 57 i)) (Bool.rec (f 58) (f 59) (Nat.ble 59 i)) (Nat.ble 58 i)) (Bool.rec (Bool.rec (f 60) (f 61) (Nat.ble 61 i)) (Bool.rec (f 62) (f 63) (Nat.ble 63 i)) (Nat.ble 62 i)) (Nat.ble 60 i)) (Nat.ble 56 i)) (Nat.ble 48 i)) (Nat.ble 32 i))

theorem selectEq (f : Nat → Nat) (i : Nat) (hi : i<2^6) : select f i=f i := by
  iterate 64
    rcases i with _|i
    · rfl
  omega

def digit (k j : Nat) := readNat k j 6
def lookup (p : Packet) (k : Nat) :=
  Nat.land (Nat.land
    (select (has p.active 6 p.palette.x) (digit k 0))
    (select (has p.active 6 p.palette.y) (digit k 6)))
    (select (has p.active 6 p.palette.z) (digit k 12))

theorem digitsEq (k : Nat) (h : k<2^18) :
    rank 6 ⟨digit k 0,digit k 6,digit k 12⟩=k := by
  simp only [rank,digit,readEq,field,Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow]
  omega

theorem cachedExact (p : Packet) : Exact p (lookup p) := by
  intro b k hk h
  have sm (j : Nat) : digit k j<2^6 := readSmall _ _ _
  have digitEq (s : Bus) (j : Nat)
      (yes : (select (has p.active 6 s) (digit k j)).testBit b=true) :
      eval s b 6 = digit k j := by
    rw [selectEq _ _ (sm j)] at yes
    exact ((atHas (by decide) (sm _) s).mp yes).2
  change ((select (has p.active 6 p.palette.x) (digit k 0) &&& select (has p.active 6 p.palette.y) (digit k 6)) &&& select (has p.active 6 p.palette.z) (digit k 12)).testBit b=true at h
  rw [Nat.testBit_and,Bool.and_eq_true,Nat.testBit_and,Bool.and_eq_true] at h
  rw [Packet.key,evalJoin _ _ 6,read,digitEq _ _ h.1.1,digitEq _ _ h.1.2,digitEq _ _ h.2]
  exact (digitsEq k hk).symm

def cached : Method := ⟨11,lookup,cachedExact⟩

end
end T31.Search.Packed.Wild
