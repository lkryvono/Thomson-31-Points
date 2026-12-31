module
public import T31.Contract13

@[expose] public section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
namespace T31.Sorted
open Speed CAP Lanes Words
noncomputable section

/-- Each packed line contains six rays in reverse order, like G.proj.
The two debit vectors are independent. Changing either of them preserves
the costly projection test, even when the flank colours differ. -/
structure Transfer where
  S : ℕ
  T : ℕ
  Y : ℕ

namespace Transfer
def flip (u : ℕ) := packSum 96 6 (fun j => G.get u (5-j))
theorem flipped (u : ℕ) (i : ℕ) (b : i<6) : G.get (flip u) i = G.get u (5-i) :=
  slot_packSum 96 6 (fun j => G.get u (5-j)) (fun j _ => slot_lt _ _ _) i b

variable (f : Transfer)
def apply (p : Page) : Page := {p with S := flip f.S, T := flip f.T}
def gate (p : Page) :=
  G.narrow 6 f.S && G.narrow 6 f.T && G.narrow (6*p.n) f.Y &&
  G.allGE (6*p.n) (p.X + G.H2*G.ones (6*p.n))
    (f.Y + G.replicateRows f.S 6 p.n + G.replicateRows f.T 6 p.n)
def ready (p : Page) := G.narrow (6*p.n) p.X && p.passes
def atLine (k q : ℕ) := G.get f.Y (6*k+(5-q/162))
theorem raw {p : Page} {S T : ℕ} (x : p.passes = true) : ({p with S := S,T := T} : Page).passes = true := by
  simp only [Page.passes] at x ⊢
  exact x
theorem offset {p : Page} (x : G.narrow (6*p.n) p.X = true) (h : f.gate p = true)
    {k q : ℕ} (a : k<p.n) (b : q<972) :
    f.atLine k q + G.get f.S (5-q/162) + G.get f.T (5-q/162) ≤ G.get (block p.X k) (5-q/162)+G.H2 := by
  simp only [gate,Bool.and_eq_true] at x h
  obtain ⟨⟨⟨s,t⟩,m⟩,z⟩ := h
  have xs := small_of x
  have ys := small_of m
  have ls := small_of s
  have rs := small_of t
  have l : p.X+G.H2*G.ones (6*p.n) =
      packSum 96 (6*p.n) (fun i => G.get p.X i + G.H2) := by
    rw [packSum_add,← rep xs.1,scalar']
  have r : f.Y+G.replicateRows f.S 6 p.n+G.replicateRows f.T 6 p.n =
      packSum 96 (6*p.n) (fun i => G.get f.Y i + G.get f.S (i%6) + G.get f.T (i%6)) := by
    rw [packSum_add,packSum_add,← rep ys.1,
      spread_repeat (by decide : 0<6) ls.1,spread_repeat (by decide : 0<6) rs.1]
  have e := all_le l r (fun i u => by have := xs.2 i u; unfold G.H2;omega)
    (fun i u => by
      have := ys.2 i u
      have := ls.2 (i%6) (by omega)
      have := rs.2 (i%6) (by omega)
      omega) z (6*k+(5-q/162)) (by omega)
  rw [show (6*k+(5-q/162))%6 = 5-q/162 by omega] at e
  have ix : G.get (block p.X k) (5-q/162) = G.get p.X (6*k+(5-q/162)) :=
    inner p.X 96 6 k _ (by omega)
  rw [ix]
  exact e
theorem toKey {p : Page} {S T k q : ℕ}
    (l : G.get S (q/162) = G.get f.S (5-q/162))
    (r : G.get T (q/162) = G.get f.T (5-q/162))
    (e : f.atLine k q + G.get f.S (5-q/162) + G.get f.T (5-q/162) ≤ G.get (block p.X k) (5-q/162)+G.H2) :
    ({p with S := S,T := T} : Page).key k q (f.atLine k q) = true := by
  simp only [Page.key, Nat.ble_eq,l,r]
  exact e
theorem key {p : Page} (x : G.narrow (6*p.n) p.X = true) (h : f.gate p = true)
    {k q : ℕ} (a : k<p.n) (b : q<972) :
    (f.apply p).key k q (f.atLine k q) = true := by
  have u : q/162 < 6 := by omega
  exact f.toKey (p:=p) (k:=k) (q:=q) (flipped f.S _ u) (flipped f.T _ u) (f.offset x h a b)

theorem passes {p : Page} (x : p.passes = true) : (f.apply p).passes = true :=
  raw (S:=flip f.S) (T:=flip f.T) x
end Transfer
end
end T31.Sorted

-- The local theorem audit includes private lemmas.
