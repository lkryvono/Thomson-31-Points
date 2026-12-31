module
public import T31.R6.Disjoint
public import T31.R6.Dis523
public import T31.R6.Dis526
public import T31.R6.Dis527
public import T31.R6.Dis528

@[expose] public section

namespace T31.Two
open Finset
set_option maxHeartbeats 1500000
theorem disjoint31 {Y : Config} (hy : minimizes Y) (sep : Separated Y)
    {i j k l : Label} (ij : i ≠ j) (kl : k ≠ l) (ki : k ≠ i) (kj : k ≠ j) (li : l ≠ i) (lj : l ≠ j) :
    1.055 < chord Y i j + chord Y k l := by
  have E := Orbit.minimum_ceiling hy
  have hu : energy Y ≤ U := by unfold U; linarith
  by_contra! h
  unfold chord at h
  have test (a b c d : Label) (ab : a ≠ b) (cd : c ≠ d)
      (ca : c ≠ a) (cb : c ≠ b) (da : d ≠ a) (db : d ≠ b)
      (z : ‖Y a-Y b‖+‖Y c-Y d‖ ≤ 1.055) : 528 < 1000*‖Y a-Y b‖ := by
    have hc : c ∈ ({a,b} : Finset Label)ᶜ := by simp [ca,cb]
    have hd : d ∈ ({a,b} : Finset Label)ᶜ := by simp [da,db]
    have h519 : (519:ℤ) < (1000:ℝ)*‖Y a-Y b‖ := by
      have u := sep a b ab
      unfold chord at u
      push_cast; linarith
    have h523 : (523:ℤ) < (1000:ℝ)*‖Y a-Y b‖ := by
      refine disStep hy hu sep (lo:=519) (hi:=523) (G:=d523grid) d523_res d523_gain d523_sc ?_ (by decide +kernel) ab cd hc hd z h519
      intro m hm
      interval_cases m
      · exact d523_m0
      · exact d523_m1
      · exact d523_m2
      · exact d523_m3
      · exact d523_m4
    have h526 : (526:ℤ) < (1000:ℝ)*‖Y a-Y b‖ := by
      refine disStep hy hu sep (lo:=523) (hi:=526) (G:=d526grid) d526_res d526_gain d526_sc ?_ (by decide +kernel) ab cd hc hd z h523
      intro m hm
      interval_cases m
      · exact d526_m0
      · exact d526_m1
      · exact d526_m2
      · exact d526_m3
      · exact d526_m4
    have h527 : (527:ℤ) < (1000:ℝ)*‖Y a-Y b‖ := by
      refine disStep hy hu sep (lo:=526) (hi:=527) (G:=d527grid) d527_res d527_gain d527_sc ?_ (by decide +kernel) ab cd hc hd z h526
      intro m hm
      interval_cases m
      · exact d527_m0
      · exact d527_m1
      · exact d527_m2
      · exact d527_m3
      · exact d527_m4
    have h528 : (528:ℤ) < (1000:ℝ)*‖Y a-Y b‖ := by
      refine disStep hy hu sep (lo:=527) (hi:=528) (G:=d528grid) d528_res d528_gain d528_sc ?_ (by decide +kernel) ab cd hc hd z h527
      intro m hm
      interval_cases m
      · exact d528_m0
      · exact d528_m1
      · exact d528_m2
      · exact d528_m3
      · exact d528_m4
    push_cast at h528
    exact h528
  linarith [test i j k l ij kl ki kj li lj h, test k l i j kl ij ki.symm li.symm kj.symm lj.symm (by linarith)]
end T31.Two
