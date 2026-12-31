module
public import T31.NodeVisit10
@[expose] public section
namespace T31.Node
open Cert
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
noncomputable section

def again10 (h : Way10) (c0 c1 c2 c3 c4 c5 c6 c7 : Node10.Tree3)
    (x0 x1 y0 y1 z0 z1 : Node10.Tree1) (q : ℕ) :=
  h.run c0 x0 y0 z0 (Node10.child q 0) &&
  h.run c1 x0 y0 z1 (Node10.child q 4) &&
  h.run c2 x0 y1 z0 (Node10.child q 36) &&
  h.run c3 x0 y1 z1 (Node10.child q 40) &&
  h.run c4 x1 y0 z0 (Node10.child q 324) &&
  h.run c5 x1 y0 z1 (Node10.child q 328) &&
  h.run c6 x1 y1 z0 (Node10.child q 360) &&
  h.run c7 x1 y1 z1 (Node10.child q 364)

def dispatch10 (s ok z m : ℕ) (u : ℕ → Bool) :=
  let a := accept10 s ok m
  let q := miss10 m a z
  Node10.pass9 a s && cond (Nat.beq q 0) true (u q)

theorem dispatch_ok {s ok z m : ℕ} {u : ℕ → Bool} (h : dispatch10 s ok z m u = true) :
    Node10.pass9 (accept10 s ok m) s = true ∧
    (Nat.beq (miss10 m (accept10 s ok m) z) 0 = true ∨ u (miss10 m (accept10 s ok m) z) = true) := by
  obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨p,?_⟩
  generalize miss10 m (accept10 s ok m) z = i at *
  cases t : Nat.beq i 0
  · right;rw [t] at q;exact q
  exact Or.inl rfl

def route10 (s ok z m : ℕ) (u : ℕ → Bool) :=
  Node10.force s fun s =>
    Node10.force (Nat.land (Nat.land (Node10.acc (Node10.flags s)) ok) m) fun a =>
      Node10.force (Nat.xor m (Nat.land m (Nat.lor a z))) fun q =>
        Node10.pass9 a s && cond (Nat.beq q 0) true (u q)
theorem route_eq (s ok z m : ℕ) (u : ℕ → Bool) :
    route10 s ok z m u = dispatch10 s ok z m u := by
  have E (a : ℕ) (k : ℕ → Bool) : Node10.force a k = k a := rfl
  unfold route10
  rw [E,E,E]
  rfl
theorem force_eq_bool (m : ℕ) (f : ℕ → Bool) : Node10.force m f = f m := rfl
theorem node_step (h : Way10) (g : Node10.Geo) (ok z m : ℕ)
    (c0 c1 c2 c3 c4 c5 c6 c7 : Node10.Tree3) (x y w : Node10.Tree1) :
    h.run (.node g ok z c0 c1 c2 c3 c4 c5 c6 c7) x y w m =
    Node10.force m fun m => cond (Nat.beq m 0) true (x.look fun rx x0 x1 => y.look fun ry y0 y1 => w.look fun rz z0 z1 =>
      route10 (h.amount g rx ry rz) ok z m
        (again10 h c0 c1 c2 c3 c4 c5 c6 c7 x0 x1 y0 y1 z0 z1)) := by rfl

variable {h : Way10} {d : Data} {F : Surface} {T : ℝ} {r : Addr}
  {t : Node10.Tree3} {x y w : Node10.Tree1} {m : ℕ}

theorem again_ok {c0 c1 c2 c3 c4 c5 c6 c7 : Node10.Tree3} {x0 x1 y0 y1 z0 z1 : Node10.Tree1}
    (b : again10 h c0 c1 c2 c3 c4 c5 c6 c7 x0 x1 y0 y1 z0 z1 m = true)
    (h0 : ∀ q, h.run c0 x0 y0 z0 q = true → Safe d F T (r.sub 0 0 0) q)
    (h1 : ∀ q, h.run c1 x0 y0 z1 q = true → Safe d F T (r.sub 0 0 1) q)
    (h2 : ∀ q, h.run c2 x0 y1 z0 q = true → Safe d F T (r.sub 0 1 0) q)
    (h3 : ∀ q, h.run c3 x0 y1 z1 q = true → Safe d F T (r.sub 0 1 1) q)
    (h4 : ∀ q, h.run c4 x1 y0 z0 q = true → Safe d F T (r.sub 1 0 0) q)
    (h5 : ∀ q, h.run c5 x1 y0 z1 q = true → Safe d F T (r.sub 1 0 1) q)
    (h6 : ∀ q, h.run c6 x1 y1 z0 q = true → Safe d F T (r.sub 1 1 0) q)
    (h7 : ∀ q, h.run c7 x1 y1 z1 q = true → Safe d F T (r.sub 1 1 1) q)
    : Safe d F T r m := by
  simp only [again10,Bool.and_eq_true] at b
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

theorem block_run {g ok z i j k} {u : ℕ → Bool}
    (R : h.Ready d F T) (P : h.P r g ok z)
    (X : h.X r.l r.x i) (Y : h.Y r.l r.y j) (Z : h.Z r.l r.z k)
    (e : route10 (h.amount g i j k) ok z m u = true)
    (sub : ∀ q, u q = true → Safe d F T r q) : Safe d F T r m := by
  rw [route_eq] at e
  obtain ⟨a,b⟩ := dispatch_ok e
  apply guard10 R P X Y Z a
  exact b.elim empty (sub _)

theorem take1 {Q : Rule1} {l n : ℕ} (a : Checked1 Q l n x)
    {k : ℕ → Node10.Tree1 → Node10.Tree1 → Bool} {D : Prop} (e : x.look k = true)
    (b : ∀ i u v, Q l n i → Checked1 Q (l+1) (2*n+0) u → Checked1 Q (l+1) (2*n+1) v →
      k i u v = true → D) : D := by
  cases a with
  | none => contradiction
  | entry p u v => exact b _ _ _ p u v e

theorem start10 {u : ℕ → Bool} (p : Node10.force m (fun n => cond (Nat.beq n 0) true (u n)) = true)
    (e : u m = true → Safe d F T r m) : Safe d F T r m := by
  rw [force_eq_bool] at p
  cases h : Nat.beq m 0
  · rw [h] at p;exact e p
  exact empty h

theorem walk10 (R : h.Ready d F T) (G : Checked3 h.P r t)
    (A : Checked1 h.X r.l r.x x) (B : Checked1 h.Y r.l r.y y) (C : Checked1 h.Z r.l r.z w)
    (e : h.run t x y w m = true) : Safe d F T r m := by
  induction G generalizing x y w m with
  | none => exact empty e
  | @entry r g ok z c0 c1 c2 c3 c4 c5 c6 c7 P _ _ _ _ _ _ _ _ ih0 ih1 ih2 ih3 ih4 ih5 ih6 ih7 =>
    rw [node_step] at e
    apply start10 (u:=fun n => x.look fun rx x0 x1 => y.look fun ry y0 y1 => w.look fun rz z0 z1 =>
      route10 (h.amount g rx ry rz) ok z n
        (again10 h c0 c1 c2 c3 c4 c5 c6 c7 x0 x1 y0 y1 z0 z1)) e
    intro start
    refine take1 A start ?_
    intro i x0 x1 X K0 K1 ax
    refine take1 B ax ?_
    intro j y0 y1 Y L0 L1 ay
    refine take1 C ay ?_
    intro k z0 z1 Z M0 M1 az
    refine block_run R P X Y Z az ?_
    intro q b
    refine again_ok b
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
