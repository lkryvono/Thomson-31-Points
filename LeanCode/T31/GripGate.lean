module
public import T31.GripBox

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane.Fix
open Cert T31.Face
noncomputable section

open Set Form Block CaseGeometry
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
def paidAt (q : B4.Pack) (n : ℕ) (f : Cert.Face) (x : B4.Extra) :=
  guardCost q n f x && jumpScore q n 0 f && jumpScore q n 1 f && jumpScore q n 2 f &&
    strips q f x
def finish (q : B4.Pack) : ℕ → List Cert.Face → List B4.Extra → Bool
  | i,[],[] => Nat.beq i 58
  | i,f::fs,x::xs => paidAt q i f x && finish q (i+1) fs xs
  | _,_,_ => false
def bills (q : B4.Pack) :=
  pins q.r.d q.r.t && finish q 0 q.r.faces q.pages
def packedOK (q : B4.Pack) (a : ℕ → ℕ) := packetOK q a && bills q
variable {q : B4.Pack} {n i j : ℕ} {a : ℕ → ℕ} {f : Cert.Face} {x : B4.Extra}
    {fs : List Cert.Face} {xs : List B4.Extra} {Y : Config} {A : Faceted Y}
theorem finish_next (e : paidAt q n f x = true) (h : finish q (n+1) fs xs = true) :
    finish q n (f::fs) (x::xs) = true := Cert.join e h
theorem finish_at (t : finish q n fs xs = true) (p : fs[i]? = some f) (s : xs[i]? = some x) :
    paidAt q (n+i) f x = true := by
  induction fs generalizing n xs i with
  | nil => simp at p
  | cons g gs ih =>
    cases xs with
    | nil => simp at s
    | cons w ws =>
      rw [finish,Bool.and_eq_true] at t
      cases i with
      | zero =>
        simp at p s
        subst g w
        exact t.1
      | succ i =>
        rw [show n+(i+1)=n+1+i by omega]
        exact ih t.2 p s
theorem bills.atFace (t : bills q = true) (p : q.r.faces[i]? = some f) (s : q.pages[i]? = some x) :
    guardCost q i f x = true ∧ (∀ j, j<3 → jumpScore q i j f = true) ∧ strips q f x = true := by
  have K := finish_at (Bool.and_eq_true_iff.mp t).2 p s
  rw [zero_add] at K
  simp only [paidAt,Bool.and_eq_true] at K
  obtain ⟨⟨⟨⟨k,l⟩,m⟩,v⟩,b⟩ := K
  refine ⟨k,?_,b⟩
  intro j hj
  interval_cases j <;> assumption
theorem bills.paid (t : bills q = true) : chargeGuard q ∧ Tiles q a := by
  refine ⟨fun i _ f x p s => (bills.atFace t p s).1,?_⟩
  intro i f x R p s
  obtain ⟨_,u,v⟩ := bills.atFace t p s
  refine ⟨R.delta (Bool.and_eq_true_iff.mp t).1 u,?_⟩
  intro j b c d hj h dom
  exact stripValid.ok (unbind (unbind (forall_ok v j hj))) h dom
theorem packed_tests (hg : Ready31 A) (code : HasCode A q.r.d)
    (ok : readOK q = true) (geo : SpotGeo q.r.t q.pg) (sn : Sensor q.r.d q.r.t a)
    (b : bills q = true) : FaceTests q Y :=
  coupled_tests hg code ok geo sn (bills.paid (a:=a) b).1 (bills.paid b).2
theorem packed_bound (hg : Ready31 A) (code : HasCode A q.r.d) (pt : PairTest A)
    (box : Box Y q.r.d) (ok : packedOK q a = true) :
    385.530838064 - ((q.r.d.mu:ℝ)/scale * (q.r.d.T/scale - Ball.Cert.Packed.dist q.r.d.C Y)) < energy Y := by
  obtain ⟨e,b⟩ := Bool.and_eq_true_iff.mp ok
  exact coupled_bound hg code pt box (bills.paid (a:=a) b).1 (bills.paid b).2 e

end
end T31.One.Lane.Fix
