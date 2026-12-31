module
public import T31.RayLines4
public import T31.Redeem13
public import T31.PXH4

@[expose] public section
set_option maxHeartbeats 0
set_option Elab.async false
set_option maxRecDepth 20000
open T31 T31.Axes T31.Rims RayLines4
namespace Clearing4
noncomputable section
def slopes (main : Bool) : List Line :=
  if main then (((((r0d0 ++ r1d0) ++ (r2d0 ++ r3d0)) ++ ((r4d0 ++ r5d0) ++ (r6d0 ++ r7d0))) ++ (((r8d0 ++ r9d0) ++ (r10d0 ++ r11d0)) ++ ((r12d0 ++ r13d0) ++ (r14d0 ++ r15d0)))) ++ ((((r16d0 ++ r17d0) ++ (r18d0 ++ r19d0)) ++ ((r20d0 ++ r21d0) ++ (r22d0 ++ r23d0))) ++ (((r24d0 ++ r25d0) ++ (r26d0 ++ r27d0)) ++ ((r28d0 ++ r29d0) ++ (r30d0 ++ (r31d0 ++ r32d0)))))) else
    ((((((r0d1 ++ r0d2) ++ (r1d1 ++ r1d2)) ++ ((r2d1 ++ r2d2) ++ (r3d1 ++ r3d2))) ++ (((r4d1 ++ r4d2) ++ (r5d1 ++ r5d2)) ++ ((r6d1 ++ r6d2) ++ (r7d1 ++ r7d2)))) ++ ((((r8d1 ++ r8d2) ++ (r9d1 ++ r9d2)) ++ ((r10d1 ++ r10d2) ++ (r11d1 ++ r11d2))) ++ (((r12d1 ++ r12d2) ++ (r13d1 ++ r13d2)) ++ ((r14d1 ++ r14d2) ++ (r15d1 ++ (r15d2 ++ r16d1)))))) ++ (((((r16d2 ++ r17d1) ++ (r17d2 ++ r18d1)) ++ ((r18d2 ++ r19d1) ++ (r19d2 ++ r20d1))) ++ (((r20d2 ++ r21d1) ++ (r21d2 ++ r22d1)) ++ ((r22d2 ++ r23d1) ++ (r23d2 ++ r24d1)))) ++ ((((r24d2 ++ r25d1) ++ (r25d2 ++ r26d1)) ++ ((r26d2 ++ r27d1) ++ (r27d2 ++ r28d1))) ++ (((r28d2 ++ r29d1) ++ (r29d2 ++ r30d1)) ++ ((r30d2 ++ r31d1) ++ (r31d2 ++ (r32d1 ++ r32d2)))))))
theorem appendOK {x y : List Line} {m : Bool}
    (a : x.all (fun l => l.fits axis m) = true) (b : y.all (fun l => l.fits axis m) = true) :
    (x++y).all (fun l => l.fits axis m) = true := by rw [List.all_append,a,b];rfl
theorem done (m : Bool) : ∀ l ∈ slopes m, l.fits axis m = true := by
  apply List.all_eq_true.mp
  cases m with
  | false => exact (appendOK (appendOK (appendOK (appendOK (appendOK (appendOK legalr0d1 legalr0d2) (appendOK legalr1d1 legalr1d2)) (appendOK (appendOK legalr2d1 legalr2d2) (appendOK legalr3d1 legalr3d2))) (appendOK (appendOK (appendOK legalr4d1 legalr4d2) (appendOK legalr5d1 legalr5d2)) (appendOK (appendOK legalr6d1 legalr6d2) (appendOK legalr7d1 legalr7d2)))) (appendOK (appendOK (appendOK (appendOK legalr8d1 legalr8d2) (appendOK legalr9d1 legalr9d2)) (appendOK (appendOK legalr10d1 legalr10d2) (appendOK legalr11d1 legalr11d2))) (appendOK (appendOK (appendOK legalr12d1 legalr12d2) (appendOK legalr13d1 legalr13d2)) (appendOK (appendOK legalr14d1 legalr14d2) (appendOK legalr15d1 (appendOK legalr15d2 legalr16d1)))))) (appendOK (appendOK (appendOK (appendOK (appendOK legalr16d2 legalr17d1) (appendOK legalr17d2 legalr18d1)) (appendOK (appendOK legalr18d2 legalr19d1) (appendOK legalr19d2 legalr20d1))) (appendOK (appendOK (appendOK legalr20d2 legalr21d1) (appendOK legalr21d2 legalr22d1)) (appendOK (appendOK legalr22d2 legalr23d1) (appendOK legalr23d2 legalr24d1)))) (appendOK (appendOK (appendOK (appendOK legalr24d2 legalr25d1) (appendOK legalr25d2 legalr26d1)) (appendOK (appendOK legalr26d2 legalr27d1) (appendOK legalr27d2 legalr28d1))) (appendOK (appendOK (appendOK legalr28d2 legalr29d1) (appendOK legalr29d2 legalr30d1)) (appendOK (appendOK legalr30d2 legalr31d1) (appendOK legalr31d2 (appendOK legalr32d1 legalr32d2)))))))
  | true => exact (appendOK (appendOK (appendOK (appendOK (appendOK legalr0d0 legalr1d0) (appendOK legalr2d0 legalr3d0)) (appendOK (appendOK legalr4d0 legalr5d0) (appendOK legalr6d0 legalr7d0))) (appendOK (appendOK (appendOK legalr8d0 legalr9d0) (appendOK legalr10d0 legalr11d0)) (appendOK (appendOK legalr12d0 legalr13d0) (appendOK legalr14d0 legalr15d0)))) (appendOK (appendOK (appendOK (appendOK legalr16d0 legalr17d0) (appendOK legalr18d0 legalr19d0)) (appendOK (appendOK legalr20d0 legalr21d0) (appendOK legalr22d0 legalr23d0))) (appendOK (appendOK (appendOK legalr24d0 legalr25d0) (appendOK legalr26d0 legalr27d0)) (appendOK (appendOK legalr28d0 legalr29d0) (appendOK legalr30d0 (appendOK legalr31d0 legalr32d0))))))
end
end Clearing4

-- The local theorem audit includes private lemmas.
