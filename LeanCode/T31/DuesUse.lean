module
public import T31.DuesGate
@[expose] public section
noncomputable section
namespace G16.Zone
open Pane G16.Bridge G16.Production T31 T31.Axes T31.Rims T31.Words
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 22000

theorem poly_ok {x y : RP} (h : samePoly x y=true) : x=y := by
  simp only [samePoly,Bool.and_eq_true,Nat.beq_eq,decide_eq_true_eq] at h
  cases x;cases y;simp_all
theorem piece_ok {x : Piece} {a : Axis} {j : Nat} (h : samePiece x a j=true) : x=a.band j := by
  simp only [samePiece,Bool.and_eq_true,Nat.beq_eq] at h
  obtain ⟨⟨⟨l,u⟩,v⟩,w⟩ := h
  cases x with
  | mk x y z q =>
    dsimp at *
    cases q
    · rw [l,u,v];rfl
    · contradiction

variable {a : Axis} {d : Limiter} {h : Hue} {s : Pane.Sheet} {b : Radials}
  {i j k o l v W K x y : Nat} {side main : Bool}
theorem allowed_limb (e : h.axis i j k o) : limb h i o=true := by
  by_contra v
  simp [limb,Nat.beq_eq] at v
  have t := (e.2.2.2.2 v.1.1).1
  rw [v.1.2,v.2] at t
  simp only [if_true] at t;omega
theorem fair_true (e : h.axis i j k o) : fair h i j k o=true :=
  decide_eq_true e.2.2.2.2

theorem Equipped.hit (good : Equipped d a h s b)
    (e : h.axis i j k o) (hi : x+1<s.grid.n) (w : a.active x=true)
    (pay : permitted d h i j k o (Axis.tip x side) y=true)
    (line : RayHit b main W K v (i+4) (h.cost l j k)) :
    Hit b (tag h a x i j k o l v) side main
      (_root_.Speed.G.node s.grid.N (Axis.tip x side)) W K y := by
  have r := good x (Nat.zero_le _) (by omega)
  simp only [registerPair,w,cond_true,Bool.and_eq_true] at r
  have t : register d a h s b x side=true := by cases side;exact r.1;exact r.2
  refine ⟨line,?_⟩
  cases ax : b.reg[d.number x side]? with
  | none => simp [register,ax] at t
  | some q =>
    simp only [register,ax,Bool.and_eq_true,Nat.beq_eq,beq_iff_eq] at t
    obtain ⟨⟨⟨eq,u⟩,p⟩,f⟩ := t
    have z := lane (lane f _ e.1) _ e.2.2.2.1
    simp only [certify,allowed_limb e,cond_true,Bool.and_eq_true,List.any_eq_true,
      decide_eq_true_eq] at z
    obtain ⟨⟨f,g,r⟩,m,n,t1,t2⟩ := z
    refine ⟨q,List.mem_of_getElem? ax,(piece_ok eq).symm,?_,p,u,
      d.tax i o (Axis.tip x side),?_,of_decide_eq_true pay⟩
    · change h.poly i o (a.upper x) ∈ _
      rw [poly_ok r];exact g
    · change (h.poly i o (a.upper x),_) ∈ _
      rw [poly_ok t2,←t1];exact n
end G16.Zone
end
