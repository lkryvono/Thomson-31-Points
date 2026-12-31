module
public import T31.Triad5
public import T31.Lift5
@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
namespace Cert.Triad5
open Cert Fast4 Pool5
noncomputable section
theorem top_cycle (x y z : ℕ) :
   minN x (minN y z) = minN y (minN z x) ∧ maxN x (maxN y z) = maxN y (maxN z x) := by
  change x-(x-(y-(y-z))) = y-(y-(z-(z-x))) ∧ x+(y+(z-y)-x) = y+(z+(x-z)-y)
  omega
theorem g_rotate (a b c : SideBox) : gMeet b c a = gMeet a b c ∧ gMin b c a = gMin a b c := by
  have E : gMin b c a = gMin a b c := (top_cycle _ _ _).2.symm
  have F : Fast4.top b c a = Fast4.top a b c := congrArg (minN (big+unit)) (top_cycle _ _ _).1.symm
  exact ⟨congrArg₂ I.mk E F,E⟩
theorem p_rotate (a b c : SideBox) :
    Nat.add (Nat.add (penalty b c a) (penalty c a b)) (penalty a b c) =
    Nat.add (Nat.add (penalty a b c) (penalty b c a)) (penalty c a b) := by
  change penalty b c a + penalty c a b + penalty a b c = penalty a b c + penalty b c a + penalty c a b
  omega
variable {k kn : ℕ} {m : Row} {u t : Frame}
theorem ieq {a b : I} (x : a.l=b.l) (y : a.h=b.h) : a=b := by
  cases a; cases b; congr
theorem det_match (h : stride u t = true) :
    u.rej = false ∧ fromTab u.left.ax 7 = fromTab t.left.ax 7 := by
  simp only [stride,Bool.and_eq_true,Nat.beq_eq] at h
  obtain ⟨⟨E,x⟩,y⟩ := h
  exact ⟨by simpa using E,ieq x y⟩
theorem check_cycle (e : stride u (cycle u) = true) :
    check k kn m (cycle u) = true ↔ check k kn m u = true := by
  obtain ⟨r,d⟩ := det_match e
  change fromTab u.left.ax 7 = fromTab u.mid.ax 7 at d
  let a := cellAt m u.left.code
  let b := cellAt m u.mid.code
  let c := cellAt m u.right.code
  have ⟨G,M⟩ := g_rotate a b c
  have P := p_rotate a b c
  dsimp only [a,b,c] at G M P
  simp only [check,cycle,r,Bool.cond_false,cellValid,G,M,P,d,Bool.or_eq_true,Bool.and_eq_true]
  constructor
  · rintro (⟨⟨x,y⟩,z⟩|⟨⟨⟨x,y⟩,z⟩,h⟩)
    · exact .inl ⟨⟨z,x⟩,y⟩
    obtain ⟨⟨⟨⟨⟨⟨⟨l,X⟩,Y⟩,Z⟩,s⟩,f⟩,v⟩,Q⟩ := h
    obtain ⟨⟨⟨⟨⟨⟨⟨i,j⟩,o⟩,L⟩,R⟩,U⟩,V⟩,W⟩ := Q
    exact .inr ⟨⟨⟨y,z⟩,x⟩,⟨⟨⟨⟨⟨⟨⟨l,Z⟩,X⟩,Y⟩,v⟩,s⟩,f⟩,⟨⟨⟨⟨⟨⟨⟨o,i⟩,j⟩,L⟩,R⟩,W⟩,U⟩,V⟩⟩⟩
  · rintro (⟨⟨x,y⟩,z⟩|⟨⟨⟨x,y⟩,z⟩,h⟩)
    · exact .inl ⟨⟨y,z⟩,x⟩
    obtain ⟨⟨⟨⟨⟨⟨⟨l,X⟩,Y⟩,Z⟩,s⟩,f⟩,v⟩,Q⟩ := h
    obtain ⟨⟨⟨⟨⟨⟨⟨i,j⟩,o⟩,L⟩,R⟩,U⟩,V⟩,W⟩ := Q
    exact .inr ⟨⟨⟨z,x⟩,y⟩,⟨⟨⟨⟨⟨⟨⟨l,Y⟩,Z⟩,X⟩,f⟩,v⟩,s⟩,⟨⟨⟨⟨⟨⟨⟨j,o⟩,i⟩,L⟩,R⟩,V⟩,W⟩,U⟩⟩⟩
end
end Cert.Triad5
