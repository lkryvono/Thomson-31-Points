module
public import T31.BillBlock
@[expose] public section
noncomputable section
namespace T31.Search.Surface.Invoice
open T31.Net Packed Packed.Pilot T31.CaseGeometry T31.Tariff
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 22000

def each (w f g : Nat) (next : Nat → Bool) :=
  bif Nat.beq w 0 then next 2 && next 3 && (!(Nat.beq f 1) || next 1) &&
    (!(Nat.beq g 1) || next 4) else next w
theorem expand {w f g : Nat} {next : Nat → Bool} (h : each w f g next=true) :
    ∀ j ∈ choices w f g, next j=true := by
  by_cases a : w=0
  · subst w
    by_cases b : f=1 <;> by_cases c : g=1 <;>
      simp [each,choices,b,c] at h ⊢ <;> aesop
  · have u : Nat.beq w 0=false := Bool.eq_false_iff.mpr (fun z => a (Nat.beq_eq.mp z))
    simpa [choices,a] using (show next w=true by simpa [each,u] using h)

def fastCount (r j : Nat) := bif Nat.beq (Nat.add j 3) r then 1 else 0
def fill (K root f g : Nat) (yes : Nat → Nat → Bool) :
    Nat → Nat → Nat → Nat → Nat → Bool
 | 0,_,_,v,b => yes v b
 | n+1,w,q,v,b => each (Nat.mod w 6) f g fun j =>
   fill K root f g yes n (Nat.div w 6) (Nat.mul q K)
    (Nat.add v (Nat.mul q (Nat.sub j 1))) (Nat.add b (fastCount root j))

theorem fill_ok {K root f g : Nat} {yes : Nat → Nat → Bool}
    {n w q v b p u : Nat} {ok : Nat → Bool}
    (h : fill K root f g yes n w q v b=true)
    (e : ∀ a, yes (v+q*base K n a) (b+occurrences root n a)=true → ok (u+p*a)=true) :
    visits f g ok n w p u = true := by
  induction n generalizing w q v b p u with
  | zero =>
    rw [visits]
    simpa only [Nat.mul_zero,Nat.add_zero] using e 0 (by simpa [base,occurrences,fill] using h)
  | succ n ih =>
    rw [visits]
    rw [fill] at h
    apply List.all_eq_true.mpr
    intro j hj
    have d := expand h j hj
    have z : j<6 := by
      unfold choices at hj
      split_ifs at hj <;> simp at hj <;> omega
    apply ih d
    intro a ha
    have k : (j+6*a)%6=j := by omega
    have t : (j+6*a)/6=a := by omega
    rw [show u+p*j+p*6*a = u+p*(j+6*a) by ring]
    apply e
    have mk : Nat.mod (j+6*a) 6=j := k
    have dk : Nat.div (j+6*a) 6=a := t
    simp only [base,occurrences,k,t,mk,dk]
    change yes (v+q*(j-1+K*base K n a)) (b+(occurrences root n a+fastCount root j))=true
    rw [Nat.mul_add,←Nat.mul_assoc,←Nat.add_assoc,Nat.add_comm (occurrences _ _ _),←Nat.add_assoc]
    exact ha
end T31.Search.Surface.Invoice
end
