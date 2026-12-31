module
public import T31.NodeRoot9
public import T31.NodeLift9
@[expose] public section
namespace T31.Node
open Cert T31.One Lane
noncomputable section
set_option maxHeartbeats 1300000

def Priced (X Y Z : Segment) (F : Surface) (T : ℝ) :=
  ∃ u v w β, 0 ≤ β ∧ Charge X Y Z F u v w ∧ CoversFee X Y Z F T u v w β

def AxisBits (d : Data) (a : Addr) (m : ℕ) (p : Segment → Segment → Segment → Prop) :=
  AtMask m fun i j k => p (axis d a.l a.x i) (axis d a.l a.y j) (axis d a.l a.z k)

def Pending (d : Data) (F : Surface) (T : ℝ) (r : Addr) (m f : ℕ) :=
  Safe d F T r f → Safe d F T r m

variable {d : Data} {F : Surface} {T : ℝ} {r : Addr} {m a f z b : ℕ}

theorem priced_ok (p : AxisBits d r a (fun x y z => Priced x y z F T)) : Safe d F T r a := by
  intro i j k hi hj hk n
  obtain ⟨_,_,_,_,h,u,v⟩ := p i j k hi hj hk n
  exact Charge.lift supportOK lifted u h v

theorem block9 (inc : included m a f z b = true)
    (pa : AxisBits d r a (fun x y z => Priced x y z F T))
    (pz : AxisBits d r z Dead) (pb : AxisBits d r b (fun x y z => Priced x y z F T)) :
    Pending d F T r m f := by
  intro unresolved
  apply combine inc (priced_ok pa) unresolved _ (priced_ok pb)
  intro i j k hi hj hk n
  exact dead_safe supportOK (pz i j k hi hj hk n) F T

theorem close9 (s : Pending d F T r m 0) : Safe d F T r m := s (empty rfl)

def branch (d : Data) (F : Surface) (T : ℝ) (r : Addr) (f i j k : ℕ) :=
  Safe d F T (r.sub i j k) (child f (oct i j k))

theorem split2 {S : ℕ → Prop} (x : S 0) (y : S 1) : ∀ i, i<2 → S i := by
  intro i h
  interval_cases i <;> assumption

theorem split3 {S : ℕ → Prop} (x : S 0) (y : S 1) (z : S 2) : ∀ i, i<3 → S i := by
  intro i h
  interval_cases i <;> assumption

theorem step9 (s : Pending d F T r m f)
    (a0 : branch d F T r f 0 0 0) (a1 : branch d F T r f 0 0 1)
    (a2 : branch d F T r f 0 1 0) (a3 : branch d F T r f 0 1 1)
    (a4 : branch d F T r f 1 0 0) (a5 : branch d F T r f 1 0 1)
    (a6 : branch d F T r f 1 1 0) (a7 : branch d F T r f 1 1 1) : Safe d F T r m := by
  apply s
  apply by_children child_ok
  intro i j k a b c
  interval_cases i <;> interval_cases j <;> interval_cases k
  · exact a0
  · exact a1
  · exact a2
  · exact a3
  · exact a4
  · exact a5
  · exact a6
  · exact a7

theorem empty_branch {i j k : ℕ} (u : Nat.beq (child f (oct i j k)) 0 = true) :
    branch d F T r f i j k := empty u

end
end T31.Node
