module
public import T31.NodeRetry10
@[expose] public section
namespace T31.Node
open Cert Node10
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
noncomputable section

inductive VerifiedHint (d : Data) : Addr → Hint10 → Tree3 → Prop
  | plain {r t} (ok : Checked3 (GeoSpec10 d) r t) : VerifiedHint d r .nil t
  | missing (r n e u0 u1 u2 u3 u4 u5 u6 u7) :
      VerifiedHint d r (.node n e u0 u1 u2 u3 u4 u5 u6 u7) .nil
  | branch {r : Addr} {g ok z n e u0 u1 u2 u3 u4 u5 u6 u7 c0 c1 c2 c3 c4 c5 c6 c7}
      (G : GeoSpec10 d r g ok z) (H : extra10 d r ok n e)
      (a0 : VerifiedHint d (r.sub 0 0 0) u0 c0)
      (a1 : VerifiedHint d (r.sub 0 0 1) u1 c1)
      (a2 : VerifiedHint d (r.sub 0 1 0) u2 c2)
      (a3 : VerifiedHint d (r.sub 0 1 1) u3 c3)
      (a4 : VerifiedHint d (r.sub 1 0 0) u4 c4)
      (a5 : VerifiedHint d (r.sub 1 0 1) u5 c5)
      (a6 : VerifiedHint d (r.sub 1 1 0) u6 c6)
      (a7 : VerifiedHint d (r.sub 1 1 1) u7 c7)

      : VerifiedHint d r (.node n e u0 u1 u2 u3 u4 u5 u6 u7)
        (.node g ok z c0 c1 c2 c3 c4 c5 c6 c7)

def Plan10.hinted (p : Plan10) (u : Hint10) :=
  walkHint10 p.long p.face p.x p.y p.z u

variable {p : Plan10} {r : Addr} {d : Data} {T : ℝ} {m : ℕ}

theorem down10_ok {v0 v1 v2 v3 v4 v5 v6 v7 : Runner10} {c0 c1 c2 c3 c4 c5 c6 c7 : Tree3}
    {x0 x1 y0 y1 z0 z1 : Tree1}
    (b : down10 v0 v1 v2 v3 v4 v5 v6 v7 c0 c1 c2 c3 c4 c5 c6 c7 x0 x1 y0 y1 z0 z1 m = true)
    (h0 : ∀ q, v0 c0 x0 y0 z0 q = true → Safe d (p.F d) T (r.sub 0 0 0) q)
    (h1 : ∀ q, v1 c1 x0 y0 z1 q = true → Safe d (p.F d) T (r.sub 0 0 1) q)
    (h2 : ∀ q, v2 c2 x0 y1 z0 q = true → Safe d (p.F d) T (r.sub 0 1 0) q)
    (h3 : ∀ q, v3 c3 x0 y1 z1 q = true → Safe d (p.F d) T (r.sub 0 1 1) q)
    (h4 : ∀ q, v4 c4 x1 y0 z0 q = true → Safe d (p.F d) T (r.sub 1 0 0) q)
    (h5 : ∀ q, v5 c5 x1 y0 z1 q = true → Safe d (p.F d) T (r.sub 1 0 1) q)
    (h6 : ∀ q, v6 c6 x1 y1 z0 q = true → Safe d (p.F d) T (r.sub 1 1 0) q)
    (h7 : ∀ q, v7 c7 x1 y1 z1 q = true → Safe d (p.F d) T (r.sub 1 1 1) q)
    : Safe d (p.F d) T r m := by
  simp only [down10,Bool.and_eq_true] at b
  obtain ⟨⟨⟨⟨⟨⟨⟨b0,b1⟩,b2⟩,b3⟩,b4⟩,b5⟩,b6⟩,b7⟩ := b
  apply by_children child_ok
  intro u v w i j k
  interval_cases u <;> interval_cases v <;> interval_cases w
  · exact h0 _ b0
  · exact h1 _ b1
  · exact h2 _ b2
  · exact h3 _ b3
  · exact h4 _ b4
  · exact h5 _ b5
  · exact h6 _ b6
  · exact h7 _ b7

theorem hint_step (p : Plan10) (d : Data) (n e ok z m : ℕ) (g : Geo)
    (u0 u1 u2 u3 u4 u5 u6 u7 : Hint10) (c0 c1 c2 c3 c4 c5 c6 c7 : Tree3)
    (x y w : Tree1) :
    p.hinted (.node n e u0 u1 u2 u3 u4 u5 u6 u7)
      (.node g ok z c0 c1 c2 c3 c4 c5 c6 c7) x y w m =
    Node10.force m fun a => cond (Nat.beq a 0) true
      (x.look fun rx x0 x1 => y.look fun ry y0 y1 => w.look fun rz z0 z1 =>
        retry10 ((p.route d).amount g rx ry rz) ok z n e a
          (down10 (p.hinted u0) (p.hinted u1) (p.hinted u2) (p.hinted u3) (p.hinted u4) (p.hinted u5) (p.hinted u6) (p.hinted u7)
            c0 c1 c2 c3 c4 c5 c6 c7 x0 x1 y0 y1 z0 z1)) := rfl

theorem walkHint10_ok {t : Tree3} {u : Hint10} {x y w : Tree1}
    (R : p.Valid d T) (G : VerifiedHint d r u t)
    (A : Checked1 (p.route d).X r.l r.x x) (B : Checked1 (p.route d).Y r.l r.y y)
    (C : Checked1 (p.route d).Z r.l r.z w)
    (e : p.hinted u t x y w m = true) : Safe d (p.F d) T r m := by
  induction G generalizing x y w m with
  | plain ok => exact p.run_ok d T R ok A B C e
  | missing => exact empty e
  | @branch r g ok z n ht u0 u1 u2 u3 u4 u5 u6 u7 c0 c1 c2 c3 c4 c5 c6 c7 P H
      _ _ _ _ _ _ _ _ ih0 ih1 ih2 ih3 ih4 ih5 ih6 ih7 =>
    rw [hint_step p d] at e
    apply start10 (u:=fun a => x.look fun rx x0 x1 => y.look fun ry y0 y1 => w.look fun rz z0 z1 =>
        retry10 ((p.route d).amount g rx ry rz) ok z n ht a
          (down10 (p.hinted u0) (p.hinted u1) (p.hinted u2) (p.hinted u3) (p.hinted u4) (p.hinted u5) (p.hinted u6) (p.hinted u7)
            c0 c1 c2 c3 c4 c5 c6 c7 x0 x1 y0 y1 z0 z1)) e
    intro start
    refine take1 A start ?_
    intro i x0 x1 X K0 K1 ax
    refine take1 B ax ?_
    intro j y0 y1 Y L0 L1 ay
    refine take1 C ay ?_
    intro k z0 z1 Z M0 M1 az
    refine retry10_ok R P H X Y Z az ?_
    intro q b
    refine down10_ok b
      (fun _ x => ih0 K0 L0 M0 x)
      (fun _ x => ih1 K0 L0 M1 x)
      (fun _ x => ih2 K0 L1 M0 x)
      (fun _ x => ih3 K0 L1 M1 x)
      (fun _ x => ih4 K1 L0 M0 x)
      (fun _ x => ih5 K1 L0 M1 x)
      (fun _ x => ih6 K1 L1 M0 x)
      (fun _ x => ih7 K1 L1 M1 x)

end
end T31.Node
