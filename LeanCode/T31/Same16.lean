module
public import T31.Pure16
public import T31.ArcSpeed
public import T31.Certificates.Stock.Stock16

@[expose] public section
set_option maxHeartbeats 320000
set_option maxRecDepth 8192
namespace G16
noncomputable section

theorem every_eq : Lanes.every = T31.Lanes.every := by
  funext p n
  induction n with
  | zero => rfl
  | succ n ih => rw [Lanes.every,T31.Lanes.every,ih]

theorem gather_eq : Lanes.gather = T31.Lanes.gather := by
  funext n T I R m
  induction m with
  | zero => rfl
  | succ m ih => rw [Lanes.gather,T31.Lanes.gather,ih];rfl

namespace Speed
theorem ssStep (ll hh n : Nat) :
    series ll hh (n+1) =
    (fun k x y p =>
     let u := Nat.div (Nat.mul x ll) S
     let v := above (Nat.mul y hh) S
     let q := Nat.sub (Nat.add p (Nat.div x k)) (above v (Nat.add k 2))
     series ll hh n (Nat.add k 4) (Nat.div (Nat.mul u ll) S) (above (Nat.mul v hh) S) q) := rfl
end Speed
theorem series_eq : Speed.series = _root_.Speed.series := by
  funext x y n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Speed.ssStep,T31.One.Arc.ssStep,ih]
    rfl

theorem go_eq : Speed.small.go = _root_.Speed.small.go := by
  funext x y n a b u v
  induction n generalizing a b u v with
  | zero => rfl
  | succ n ih => rw [Speed.small.go,_root_.Speed.small.go,ih];rfl

theorem small_eq : Speed.small = _root_.Speed.small := by
  funext x y u
  simp only [Speed.small,_root_.Speed.small,go_eq,series_eq]
  rfl

theorem angle_eq : Speed.angle = _root_.Speed.angle := by
  funext x y u
  simp only [Speed.angle,Speed.atan,Speed.red,small_eq]
  rfl

theorem check_eq : Fix.checkV = T31.Fix.checkV := by
  funext n l m v
  simp only [Fix.checkV,Fix.acode,angle_eq]
  rfl

theorem label_eq : Lanes.header = T31.Lanes.header := by
  funext f N W n T
  simp only [Lanes.header,Lanes.roomBook,every_eq]
  rfl
theorem bank_eq : Lanes.bank = T31.Lanes.bank := by
  funext f W
  simp only [Lanes.bank,every_eq]
  rfl
theorem cost_eq : Lanes.lossCheck = T31.Lanes.lossCheck := by
  funext f N D W B b
  rfl

theorem Speed.F.weigh_eq : Speed.F.weigh = _root_.Speed.F.weigh := by
  funext n W X k
  induction k with
  | zero => rfl
  | succ k ih => rw [Speed.F.weigh,_root_.Speed.F.weigh,ih];rfl

theorem Speed.F.gains_eq : Speed.F.gains = _root_.Speed.F.gains := by
  funext n W X k
  induction k with
  | zero => rfl
  | succ k ih => rw [Speed.F.gains,_root_.Speed.F.gains,ih];rfl

theorem Speed.F.charge_eq : Speed.F.charge = _root_.Speed.F.charge := by
  funext n W X k
  induction k with
  | zero => rfl
  | succ k ih => rw [Speed.F.charge,_root_.Speed.F.charge,ih];rfl

theorem Pilot.F.weigh_eq : Pilot.F.weigh = _root_.Pilot.F.weigh := by
  funext n W X k
  induction k with
  | zero => rfl
  | succ k ih => rw [Pilot.F.weigh,_root_.Pilot.F.weigh,ih];rfl

theorem Pilot.F.gains_eq : Pilot.F.gains = _root_.Pilot.F.gains := by
  funext n W X k
  induction k with
  | zero => rfl
  | succ k ih => rw [Pilot.F.gains,_root_.Pilot.F.gains,ih];rfl

def Speed.F.Axis.toT (a : Speed.F.Axis) : _root_.Speed.F.Axis := ⟨a.w,a.d₀,a.d₁,a.d₂⟩
def Speed.F.Shared.toT (g : Speed.F.Shared) : _root_.Speed.F.Shared :=
  ⟨g.x.toT,g.y.toT,g.z.toT,g.vec,g.n,g.V,g.B⟩

theorem axis_eq (f : Bool) (N W n T j : ℕ) :
    (Lanes.axis f N W n T j).toT = T31.Lanes.axis f N W n T j := by
  cases f <;> simp only [Lanes.axis,T31.Lanes.axis,T31.Lanes.toAxis,Lanes.toAxis,Speed.F.Axis.toT,
    _root_.Pilot.F.axis,_root_.Speed.F.axis,Bool.false_eq_true,↓reduceIte,Pilot.F.axis,Speed.F.axis,
    Speed.F.weigh_eq,Speed.F.gains_eq,Speed.F.charge_eq,Pilot.F.weigh_eq,Pilot.F.gains_eq,
    Speed.F.col,_root_.Speed.F.col,Speed.F.ones,_root_.Speed.F.ones,Speed.F.mask,_root_.Speed.F.mask,
    Pilot.F.col,_root_.Pilot.F.col,Pilot.F.ones,_root_.Pilot.F.ones,Pilot.F.mask,_root_.Pilot.F.mask,
    Speed.F.node,_root_.Speed.F.node,Pilot.F.node,_root_.Pilot.F.node,
    Speed.field,_root_.Speed.field,Pilot.field,_root_.Pilot.field]
theorem shared_eq (f : Bool) (N W V B n T : ℕ) :
    (Lanes.shared f N W V B n T).toT = T31.Lanes.shared f N W V B n T := by
  simp only [Lanes.shared,Speed.F.Shared.toT,axis_eq]
  rfl
theorem pass_eq (f : Bool) (g : Speed.F.Shared) (b : ℕ) :
    Lanes.pass f g b = T31.Lanes.pass f g.toT b := rfl
end
end G16
