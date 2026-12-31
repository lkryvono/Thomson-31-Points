module
public import T31.Hint10
@[expose] public section
namespace T31.Node
open Cert
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
noncomputable section

def extra10 (d : Data) (r : Addr) (ok n e : ℕ) :=
  n = 0 ∨ Heights10 e ∧ AtMask ok (CheckHeight d r (65536*e))

theorem forced_bool {a : ℕ} {u : ℕ → Bool} (e : Node10.force a u = true) : u a = true := e
theorem condLeft {p x y : Bool} (h : p=true) (e : cond p x y = true) : x=true := by rw [h] at e; exact e
theorem condRight {p x y : Bool} (h : p=false) (e : cond p x y = true) : y=true := by rw [h] at e; exact e
theorem retry_cases {s ok z n e m : ℕ} {u : ℕ → Bool}
    (b : retry10 s ok z n e m u = true) :
    route10 s ok z m u = true ∨
    (n ≠ 0 ∧ n ≤ 2^20 ∧ Node10.pass9 (accept10 s ok m) s = true ∧
     Node10.pass9 (accept10 (boosted s e n) ok m) (boosted s e n) = true ∧
     finish10 (residue10 m (accept10 s ok m) (accept10 (boosted s e n) ok m) z) u = true) := by
  cases h : Nat.beq n 0
  · right
    have q : n ≠ 0 := by intro t;rw [t] at h; contradiction
    unfold retry10 at b
    have H := condRight h b
    obtain ⟨cap,r⟩ := Bool.and_eq_true_iff.mp H
    have E := forced_bool r
    have J := forced_bool E
    obtain ⟨a,t⟩ := Bool.and_eq_true_iff.mp J
    have p := forced_bool t
    have v := forced_bool p
    obtain ⟨c,d⟩ := Bool.and_eq_true_iff.mp v
    exact ⟨q,Nat.ble_eq.mp cap,a,c,forced_bool d⟩
  left
  unfold retry10 at b
  exact condLeft h b

theorem finish10_ok {q : ℕ} {u : ℕ → Bool} {d F T r}
    (h : finish10 q u = true) (next : ∀ i, u i = true → Safe d F T r i) : Safe d F T r q := by
  by_cases e : Nat.beq q 0 = true
  · exact empty e
  unfold finish10 at h
  rw [Bool.eq_false_iff.mpr e] at h
  exact next _ h

theorem retry10_ok {p : Plan10} {d : Data} {T : ℝ} {r : Addr} {g ok z i j k n e m} {u : ℕ → Bool}
    (v : p.Valid d T) (P : GeoSpec10 d r g ok z) (H : extra10 d r ok n e)
    (X : (p.route d).X r.l r.x i) (Y : (p.route d).Y r.l r.y j) (Z : (p.route d).Z r.l r.z k)
    (h : retry10 ((p.route d).amount g i j k) ok z n e m u = true)
    (sub : ∀ q, u q = true → Safe d (p.F d) T r q) : Safe d (p.F d) T r m := by
  rcases retry_cases h with b|⟨w,cap,a,t,b⟩
  · exact block_run (p.ready d T v) P X Y Z b sub
  exact p.boost v ⟨P,H.resolve_left w⟩ X Y Z cap a t (finish10_ok b sub)

end
end T31.Node
