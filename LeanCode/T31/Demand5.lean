module
public import T31.Stamp
public import T31.Certificates.MarketMap.MarketMap5
public import T31.Ink5
@[expose] public section
noncomputable section
namespace G16.Bridge
open T31 T31.Words T31.Slip T31.Face T31.CaseGeometry T31.Assembly T31.Rims T31.Census
open Production Receipt31 Finset
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 22000
namespace Card
open Markets Orbit
def req5 (ok : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) (C : ℕ)
    (a : Code) (x : Offer) (m n : ℕ) :=
  Nat.blt m C && ok a.l a.p a.j a.k a.q x.u m &&
    (bif Nat.beq m n then Nat.beq (Words.point x.a x.z) (100000000 + x.a*x.u)
     else Nat.blt n C && ok a.l a.p a.j a.k a.q x.v n)
def admit5 (s : Rates) (a : Code) (m n : ℕ) (u : Ticket)
    (j : common5 m = u.val.J) (k : common5 n = u.val.K)
    (share : u.val.a = s.share a.i a.j a.k)
    (row : u.val.P = s.row a.i a.j a.p a.k)
    (ok : req5 matches5Foo 13498 a u.val m n = true) :
    Stamp ⟨hue5,s,bin5,five⟩ where
  tag := a
  t := u
  proof := by
    simp only [req5,Bool.and_eq_true,Nat.blt_eq] at ok
    refine ⟨⟨m,ok.1.1,ok.1.2,j⟩,?_,share,row⟩
    cases t : Nat.beq m n
    · have b := ok.2
      rw [t,cond_false,Bool.and_eq_true,Nat.blt_eq] at b
      exact Or.inl ⟨n,b.1,b.2,k⟩
    · have b := ok.2
      rw [t,cond_true,Nat.beq_eq] at b
      rw [Nat.beq_eq.mp t] at j
      exact Or.inr ⟨k.symm.trans j,b⟩
end Card
end G16.Bridge
end
