module
public import T31.PackedMax

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane
open Cert
noncomputable section

theorem packed_safe {n : ℕ} {h x y z : ℕ → ℕ}
    (k : Fits 36 n h) (a : Fits 64 n x) (b : Fits 64 n y) (c : Fits 64 n z)
    (test : safe4 (rep 168 n) (pack 168 n h) (pack 168 n x) (pack 168 n y) (pack 168 n z) = true)
    (i : ℕ) (hi : i<n) : SupportsQuad (h i) (x i) (y i) (z i) := by
  let o := rep 168 n
  let H := pack 168 n h
  let U := pack 168 n x
  let V := pack 168 n y
  let Z := pack 168 n z
  let r := maxF x y
  let d := gapF x y
  let e := subF h d
  have hg : Fits 64 n d := gap_size a b
  have em : Fits 36 n e := sub_size k d
  have e0 := unbind test
  have e1 : bindN ((U &&& bits (high4 o U V) 64)+(V-(V &&& bits (high4 o U V) 64))) (fun mx =>
      bindN (2*mx-(U+V)) (fun Δ => bindN (bits (high4 o H Δ) 64) (fun u =>
      bindN ((H &&& u)-(Δ &&& u)) (fun m =>
        Nat.beq (high4 o Z mx) o &&
        Nat.beq (high4 o (times36 o H (Z-mx) <<< 2) (times36 o m m)) o)))) = true := e0
  have l : (U &&& bits (high4 o U V) 64)+(V-(V &&& bits (high4 o U V) 64)) = pack 168 n r := pack_max a b
  have t : 2 * pack 168 n r - (U+V) = pack 168 n d := pack_gap .. 
  have t2 : (H &&& bits (high4 o H (pack 168 n d)) 64)-(pack 168 n d &&& bits (high4 o H (pack 168 n d)) 64)
      = pack 168 n e := pack_m k hg
  rw [l,bind_eq,t,bind_eq,bind_eq,t2,bind_eq,Bool.and_eq_true,Nat.beq_eq,Nat.beq_eq] at e1
  obtain ⟨le,t3⟩ := e1
  have ok := high_pass (fits_to c (by decide)) (fits_to (hi_size a b) (by decide)) le
  refine safe_nat (ok i hi) ?_
  unfold H o Z at t3
  have kdiff : pack 168 n z - pack 168 n r = pack 168 n (subF z r) := pack_sub ok
  have texp := times_exp k (sub_size c r)
  have texp2 := times_exp em (fits_to em (by decide : 36 ≤ 64))
  rw [kdiff,texp,Nat.shiftLeft_eq,pack_mul,texp2] at t3
  have F : Fits 164 n (fun j => h j * subF z r j * 2^2) := by
    intro j hj
    have := Nat.mul_lt_mul_of_le_of_lt (k j hj).le (show subF z r j < 2^64 from sub_size c r j hj) (by decide : 0<2^36)
    exact (Nat.mul_lt_mul_of_pos_right this (by decide : 0 < 2^2)).trans (by decide)
  have G : Fits 164 n (fun j => e j * e j) := by
    intro j hj
    exact (Nat.mul_lt_mul_of_le_of_lt (em j hj).le (em j hj) (by decide : 0<2^36)).trans (by decide)
  have f := high_pass F G t3 i hi
  change e i * e i ≤ h i * (z i-r i) * 2^2 at f
  change (e i)^2 ≤ 4*h i*(z i-r i)
  rw [sq]
  exact f.trans_eq (by ring)
end
end T31.One.Lane
