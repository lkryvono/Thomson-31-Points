module
public import T31.Quad4
public import T31.Dmix

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One
open Cert Lane
noncomputable section

structure Oct (a b c : ℝ) (x v : ℕ → ℝ) : Prop where
  q0 : SupportsQuad a (x 0) (x 1) (v 0)
  q1 : SupportsQuad a (x 2) (x 3) (v 1)
  q2 : SupportsQuad a (x 4) (x 5) (v 2)
  q3 : SupportsQuad a (x 6) (x 7) (v 3)
  q4 : SupportsQuad b (v 0) (v 1) (v 4)
  q5 : SupportsQuad b (v 2) (v 3) (v 5)
  q6 : SupportsQuad c (v 4) (v 5) (v 6)

def bil (x : ℕ → ℝ) (i : ℕ) (u v : ℝ) :=
  mixR v (mixR u (x i) (x (i+1))) (mixR u (x (i+2)) (x (i+3)))
def tri (x : ℕ → ℝ) (u v w : ℝ) :=
  mixR w (bil x 0 u v) (bil x 4 u v)
def loss (a b c u v w : ℝ) :=
  a*u*(1-u)+b*v*(1-v)+c*w*(1-w)
def inside (u : ℝ) := 0 ≤ u ∧ u ≤ 1

theorem oct_bound {a b c u v w : ℝ} {x y : ℕ → ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hu : inside u) (hv : inside v) (hw : inside w) (s : Oct a b c x y) :
    tri x u v w + loss a b c u v w ≤ y 6 := by
  have b0 := up_mono (h:=b) (quad_bound ha hu.1 hu.2 s.q0) (quad_bound ha hu.1 hu.2 s.q1) hv.1 hv.2
  have b1 := up_mono (h:=b) (quad_bound ha hu.1 hu.2 s.q2) (quad_bound ha hu.1 hu.2 s.q3) hv.1 hv.2
  have w0 := b0.trans (quad_bound hb hv.1 hv.2 s.q4)
  have w1 := b1.trans (quad_bound hb hv.1 hv.2 s.q5)
  have f := (up_mono (h:=c) w0 w1 hw.1 hw.2).trans (quad_bound hc hw.1 hw.2 s.q6)
  apply le_trans _ f
  apply le_of_eq
  norm_num [up,bil,tri,loss,mixR]
  ring

def octN (a b c : ℕ) (x : ℕ → ℕ) (i : ℕ) :=
  let u := fun j => curve a (x (2*j)) (x (2*j+1))
  let v := fun j => curve b (u (2*j)) (u (2*j+1))
  if i<4 then u i else if i<6 then v (i-4) else curve c (v 0) (v 1)

theorem scalar_oct (a b c : ℕ) (x : ℕ → ℕ) :
    Oct a b c (fun i => (x i:ℝ)) (fun i => (octN a b c x i:ℝ)) := by
  constructor <;> exact scalar_curve _ _ _

end
end T31.One
