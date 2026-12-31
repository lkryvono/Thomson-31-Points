module
public import T31.R6.Ready

@[expose] public section
namespace T31.Rims.Plan
open Face
set_option maxHeartbeats 1300000
noncomputable section
variable (D : Plan) (s : Spec)
def W (i : ℕ) := D.p.book.W (if i=0 then s.l else if i=1 then s.m else s.n)
def T (i : ℕ) (r : ℝ) :=
  let q := if i=0 then s else if i=1 then s.next else s.next.next
  D.value q.a q.x r + D.weight q * 1.12

theorem equal (r u v : ℝ) :
    P16.score (D.t.c D.L).price (D.W s) (D.T s) 0 10 20 r u v = D.score s r u v := by
  norm_num [P16.score,P16.corner,W,T,score,raw,weight,Spec.next,Labels.ang]
  ring

theorem fit (i : ℕ) (t : Spec) (hi : ∀ r, D.T s (i%9) r = D.value t.a t.x r + D.weight t*1.12)
    (wi : D.W s (i/9) = D.p.book.W t.l) {z : ℕ} {r : ℝ} (h : Coeff.applies z r) :
    P16.Fits (D.axis t z) (D.t.c D.L).price (D.W s) (D.T s) i r := by
  refine ⟨(D.t.c D.L).branch_matches _ _ h,by rw [wi];exact D.width _ _,?_⟩
  rw [hi,wi]
  change P16.S * (D.tr t.a t.x z).v r = D.value _ _ r + D.weight t*1.12 - D.weight t*1.12
  rw [add_sub_cancel_right,D.match_tr t.a t.x h]

variable {D s}
theorem Ready.nonneg (h : D.Ready) (hs : s.Valid D.p) : 0 ≤ (D.p.book.W s.l:ℝ) :=
  Int.cast_nonneg (h.labels.bound s.a hs.1.1 _ hs.2.2.2.2.2.2.2.1).1

theorem box (h : D.Ready) {X Y Z : Interval} {i j k : ℕ} {A B C l r u v : ℝ}
    (hr : r ∈ X.pts) (hu : u ∈ Y.pts) (hv : v ∈ Z.pts)
    (ra : Coeff.applies i r) (ua : Coeff.applies j u) (va : Coeff.applies k v)
    (hs : s.Valid D.p)
    (ax : P16.Axis (D.axis s i) (D.axis s.next j) (D.axis s.next.next k) X Y Z (Fix.v D.mid) (Fix.v D.dev) A)
    (ay : P16.Axis (D.axis s.next j) (D.axis s.next.next k) (D.axis s i) Y Z X (Fix.v D.mid) (Fix.v D.dev) B)
    (az : P16.Axis (D.axis s.next.next k) (D.axis s i) (D.axis s.next j) Z X Y (Fix.v D.mid) (Fix.v D.dev) C)
    (hl : (X.err A + Y.err B + Z.err C)*P16.S ≤ l)
    (tips : ∀ x, X.tip x → ∀ y, Y.tip y → ∀ z, Z.tip z → ∃ q : P16.Vertex,
      q.Correct (D.axis s i) (D.axis s.next j) (D.axis s.next.next k) x y z ∧
        q.Pays (D.p.book.W s.l) (D.p.book.W s.m) (D.p.book.W s.n) (s.fee D.p) l) :
    (s.fee D.p:ℝ) ≤ D.score s r u v := by
  rw [← equal]
  exact P16.one_box hr hu hv (D.fit s 0 s (fun _ => rfl) rfl ra)
    (D.fit s 10 s.next (fun _ => rfl) rfl ua) (D.fit s 20 s.next.next (fun _ => rfl) rfl va)
    h.mid h.dev (h.spread _ hs _) (h.spread _ hs.rot _) (h.spread _ hs.rot.rot _)
    (h.nonneg hs) (h.nonneg hs.rot) (h.nonneg hs.rot.rot) ax ay az hl tips
end
end T31.Rims.Plan
