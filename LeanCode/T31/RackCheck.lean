module
public import T31.Hue
public import T31.RackWay
public import T31.MarketRule
public import T31.BalGate
@[expose] public section
noncomputable section
namespace G16.Zone
open Toll G16.Bridge.Markets
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 22000

def checkTarget (f : Rack) (ix row common : Nat → Nat) (n : Nat) :=
  match f.get (ix n) with
  | none => false
  | some t => Nat.blt t.p 8 && Nat.blt t.q 8 &&
      Nat.beq (row n) (encode t.u t.p t.q t.rev) && Nat.beq (common n) t.J
def Ask (seek : Nat → Nat) (target : G16.Bridge.Target) (rows : List Toll.Target) :=
  ∀ l p j k q z J : Nat, p<8 → q<8 → target l p j k q z J →
    let r := Nat.blt k j || (Nat.beq k j && Nat.blt q p)
    let w := bif r then query seek l k j z else query seek l j k z
    ∃ t ∈ rows, t.J=J ∧ z<256 ∧ t.u+1=w ∧
      t.p=(bif r then q else p) ∧ t.q=(bif r then p else q) ∧ t.rev=r

theorem decoded {u p q i j k : Nat} {b c : Bool}
    (h : encode u p q b = encode i j k c)
    (s : p<8) (v : q<8) (x : j<8) (y : k<8) :
    u=i ∧ p=j ∧ q=k ∧ b=c := by
  change ((u*8+p)*8+q)*2+(bif b then 1 else 0)=((i*8+j)*8+k)*2+(bif c then 1 else 0) at h
  cases b <;> cases c <;> simp only [cond_true,cond_false] at h <;> simp <;> omega
def mapTarget (seek row common : Nat → Nat) (count : Nat) : G16.Bridge.Target :=
  fun l p j k q z J => ∃ n < count, request seek row l p j k q z n=true ∧ common n=J

theorem asked {f : Rack} {ix row common : Nat → Nat} {count : Nat}
    (h : Scope (checkTarget f ix row common) 0 count) (seek : Nat → Nat) :
    Ask seek (mapTarget seek row common count) f.flat := by
  intro l p j k q z J s v a
  obtain ⟨n,d,w,rfl⟩ := a
  have g := h _ (Nat.zero_le _) d
  cases e : f.get (ix n) with
  | none => simp [checkTarget,e] at g
  | some t =>
    simp only [checkTarget,e,Bool.and_eq_true,Nat.blt_eq,Nat.beq_eq] at g
    simp only [request,Bool.and_eq_true,Nat.blt_eq,Nat.beq_eq] at w
    have d := decoded (g.1.2.symm.trans w.2) g.1.1.1 g.1.1.2
      (by cases (_ || _) <;> first | exact s | exact v)
      (by cases (_ || _) <;> first | exact s | exact v)
    exact ⟨t,Rack.present e,g.2.symm,w.1.1,d.1 ▸ (Nat.sub_add_cancel w.1.2),d.2⟩
end G16.Zone
end
