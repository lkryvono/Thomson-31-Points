module
public import T31.Column4

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane
open Cert Finset
noncomputable section

def fullWord (n t p z y l h m k u v : ℕ) :=
  signedTerm (signedTerm (signedTerm
    (rep 168 n*(t+(ctr+U-at56 p 0)*unit) + z*at56 p 2 - y*at56 p 1)
      (at56 p 3) l h) (at56 p 4) m k) (at56 p 5) u v

def payAt (p z y l h m k u v i : ℕ) :=
  payN p (read168 z i) (read168 y i) (read168 l i) (read168 h i) (read168 m i)
     (read168 k i) (read168 u i) (read168 v i)

theorem pack_first {n z y : ℕ} (p t : ℕ) (az : Numerals n z) (ay : Numerals n y) :
    rep 168 n * (t+(ctr+U-at56 p 0)*unit) + z*at56 p 2 - y*at56 p 1 =
    pack 168 n (fun i => t+baseN p (read168 z i) (read168 y i)) := by
  have zh := congrArg (· * at56 p 2) (pack_get az.1).symm
  have yh := congrArg (· * at56 p 1) (pack_get ay.1).symm
  rw [rep_mul (by decide : 0<168),zh,yh,pack_mul,pack_mul,pack_add]
  have ok (i) (hi : i<n) := (span_pay p (az.2 i hi) (ay.2 i hi)).1
  rw [pack_sub (by
    intro i hi
    have := ok i hi
    dsimp only [read168] at *
    omega)]
  apply pack_eq
  intro i hi
  have := ok i hi
  dsimp only [baseN,read168] at *
  omega

theorem sub_four {a t : ℕ} (h : 4*t≤a) : 3*t≤a-t := by omega
theorem sub_three {a t : ℕ} (h : 3*t≤a) : t≤a-t := by omega
theorem first_four {a t : ℕ} (h : 4*t≤a) : t≤a := by omega
theorem first_three {a t : ℕ} (h : 3*t≤a) : t≤a := by omega

theorem pack_full {n z y l h m k u v : ℕ} (p t : ℕ) (az : Numerals n z) (ay : Numerals n y)
    (al : Numerals n l) (ah : Numerals n h) (am : Numerals n m) (ak : Numerals n k)
    (au : Numerals n u) (av : Numerals n v) :
    fullWord n t p z y l h m k u v =
      pack 168 n (fun i => t + payAt p z y l h m k u v i) := by
  let a := fun i => baseN p (read168 z i) (read168 y i)
  let b := fun i => signedTerm (a i) (at56 p 3) (read168 l i) (read168 h i)
  let c := fun i => signedTerm (b i) (at56 p 4) (read168 m i) (read168 k i)
  have f (i) (hi : i<n) : 4*(2*unit*2^56) ≤ a i :=
    (span_pay p (az.2 i hi) (ay.2 i hi)).2.1
  have g (i) (hi : i<n) : 3*(2*unit*2^56) ≤ b i := by
    have s := f i hi
    exact le_trans (sub_four s) (step_pay (n:=a i) (al.2 i hi) (ah.2 i hi) (show at56 p 3 < 2^56 from get_lt ..)).2.1
  have o (i) (hi : i<n) : 2*unit*2^56 ≤ c i := by
    have s := g i hi
    exact le_trans (sub_three s) (step_pay (n:=b i) (am.2 i hi) (ak.2 i hi) (show at56 p 4 < 2^56 from get_lt ..)).2.1
  unfold fullWord
  rw [pack_first p t az ay,pack_step (a:=a) t al ah (show at56 p 3 < 2^56 from get_lt ..)
    (fun i hi => first_four (f i hi)),
    pack_step (a:=b) t am ak (show at56 p 4 < 2^56 from get_lt ..) (fun i hi => first_three (g i hi)),
    pack_step t au av (show at56 p 5 < 2^56 from get_lt ..) o]
  rfl

end
end T31.One.Lane
