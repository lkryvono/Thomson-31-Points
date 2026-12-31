module
public import T31.Pilot.Rim
@[expose] public section
noncomputable section
namespace T31.Search.Surface.Invoice
open T31.CaseGeometry T31.Assembly T31.Rims T31.Census Finset Packed Packed.Star
set_option Elab.async false
set_option maxHeartbeats 2100000
set_option maxRecDepth 22000

def turned (w k : Nat) (rev : Bool) :=
  let n := Slip.center w + 4
  numeral (fun j => Slip.letter w ((k+(bif rev then n-j else j))%n) + 1) n

theorem numeral_ext {f h : Nat → Nat} (n : Nat) (eq : ∀ j<n, f j=h j) :
    numeral f n = numeral h n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [numeral,numeral,ih (fun j lt => eq _ (by omega)),eq n (by omega)]

variable {Y : Config} {A : Faceted Y} {t : Tables31} {M : Hull27.Atlas} {σ : Chart}
    {c : Nat} {u : Nat → Nat} {v : Nat → Hull27.Label} {w : Nat}

theorem numeralTurn (ready : Ready31 A) (o : Run.Orient A M) (g : Ground M t)
    (cy : Cyclic (g.target σ) c u) (seen : Slip.Seen A (pt σ c) w v) :
    (g.target σ).deg c = Slip.center w + 4 ∧
    ∃ k < Slip.center w + 4, ∃ rev, numeral
      (fun j => (g.target σ).deg (u j)-3) ((g.target σ).deg c) = turned w k rev := by
  obtain ⟨k,b,r,s⟩ := rotation o g cy seen.wheel
  refine ⟨(chartDeg o g _ _).trans seen.num.symm,k,seen.num.symm ▸ b,r,?_⟩
  unfold turned
  dsimp only
  rw [chartDeg o g σ c,seen.num]
  apply numeral_ext
  intro j hj
  let n := deg A (pt σ c)
  let m := (k+(bif r then n-j else j))%n
  have hm : m < n := Nat.mod_lt _ (Nat.zero_lt_of_lt b)
  rw [chartDeg o g σ _,s j hj,seen.letters m (by change m < n+3; omega)]
  change deg A (v m)-3 = deg A (v m)-4+1
  have low : 4 ≤ deg A (v m) := ready.four _
  omega

theorem coverOfSeen (a : Menu) (p : Charges) (ready : Ready31 A) (o : Run.Orient A M)
    (g : Ground M t) (σ : Chart)
    (tags : ∀ l, 0<l → l<4 → ∀ i, ∃ w v, Slip.Seen A i w v ∧
      ∀ k < Slip.center w + 4, ∀ rev, a.fee l (Slip.center w + 4) (turned w k rev) ≤ p l i) :
    a.Covers (g.target σ) σ p := by
  intro l lo hi i u cy
  obtain ⟨w,v,h,d⟩ := tags l lo hi (pt σ i.val)
  obtain ⟨len,k,b,rev,num⟩ := numeralTurn ready o g cy h
  rw [num,len]
  have z := d k b rev
  rw [pt_def σ i.isLt] at z
  exact z

end T31.Search.Surface.Invoice
end
