module
public import T31.NodeFlags9
public import T31.NodeBeta9
@[expose] public section
namespace T31.Node
open Cert T31.One Lane
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

-- No per-box dead subset or claimed beta mask: dead is universal,
-- paid beta cells determined by tests on the same slack as ordinary cells.
def check9 (m a f g dead slack height : Nat) (l : List (Nat × Nat)) :=
  force (beta9 slack height l) fun b =>
    included m a f dead b && included9 (Nat.lor a b) g && pass9 a slack

noncomputable section
def at9 (d : Data) (l I i : ℕ) := pos d l (8*I+i)
def idx9 (i j k : ℕ) := 81*i+9*j+k
theorem ends9 {d l I i r} (h : (axis d l I i).ends r) :
    ∃ x : ℕ, x < 2 ∧ r = at9 d l I (i+x) := by
  rcases h with h|h
  · exact ⟨0,by decide,h⟩
  exact ⟨1,by decide,by rw [at9,← add_assoc];exact h⟩

def CheckField (d : Data) (F : Surface) (T : ℝ) (r : Addr) (slack i j k : ℕ) :=
  ∃ u v w, Charge (axis d r.l r.x i) (axis d r.l r.y j) (axis d r.l r.z k) F u v w ∧
  ∀ x y z : ℕ, x<2 → y<2 → z<2 →
    T+u+v+w+cash9 slack (idx9 (i+x) (j+y) (k+z)) ≤
      F (at9 d r.l r.x (i+x)) (at9 d r.l r.y (j+y)) (at9 d r.l r.z (k+z))

def CheckHeight (d : Data) (r : Addr) (height i j k : ℕ) :=
  ∀ x y z : ℕ, x<2 → y<2 → z<2 →
    H (at9 d r.l r.x (i+x)) (at9 d r.l r.y (j+y)) (at9 d r.l r.z (k+z)) +
    (axis d r.l r.x i).pen + (axis d r.l r.y j).pen + (axis d r.l r.z k).pen ≤
      over9 height (idx9 (i+x) (j+y) (k+z))

variable {d : Data} {F : Surface} {T : ℝ} {r : Addr}
  {m a f g dead slack height i j k n : ℕ} {l : List (ℕ × ℕ)}

theorem priced9 (p : CheckField d F T r slack i j k)
    (e : n = 0 ∨ CheckHeight d r height i j k)
    (t : ∀ x y z, x<2 → y<2 → z<2 → test9 slack height n (idx9 (i+x) (j+y) (k+z)) = true) :
    Priced (axis d r.l r.x i) (axis d r.l r.y j) (axis d r.l r.z k) F T := by
  obtain ⟨u,v,w,q,h⟩ := p
  refine ⟨u,v,w,ratio9 n,by unfold ratio9; positivity,q,?_⟩
  intro X Y Z u v w
  obtain ⟨x,hx,rfl⟩ := ends9 u
  obtain ⟨y,hy,rfl⟩ := ends9 v
  obtain ⟨z,hz,rfl⟩ := ends9 w
  have P := t x y z hx hy hz
  have Q := h x y z hx hy hz
  rcases e with rfl|e
  · have c := test9_sound P
    simp only [ratio9,Nat.cast_zero,zero_div,zero_mul,add_zero] at c ⊢
    exact (le_add_of_nonneg_right c).trans Q
  exact test9_fee P (e x y z hx hy hz) Q

theorem check9_ok (ok : check9 m a f g dead slack height l = true)
    (geo : AtMask g (CheckField d F T r slack)) (dz : AxisBits d r dead Dead)
    (hg : l=[] ∨ AtMask g (CheckHeight d r height)) :
    Pending d F T r m f := by
  change (included m a f dead (beta9 slack height l) &&
    included9 (a ||| beta9 slack height l) g && pass9 a slack) = true at ok
  simp only [Bool.and_eq_true] at ok
  refine block9 ok.1.1 ?_ dz ?_
  · intro i j k hi hj hk b
    have q : bit g i j k := included9_ok ok.1.2 (by simp [Nat.testBit_or,show a.testBit _ = true from b])
    exact priced9 (height:=height) (geo i j k hi hj hk q) (Or.inl rfl)
      (fun _ _ _ u v w => zero9_ok (pass9_ok ok.2 hi hj hk b u v w) height)
  intro i j k hi hj hk b
  have q : bit g i j k := included9_ok ok.1.2 (by
    simp [Nat.testBit_or,show (beta9 slack height l).testBit _ = true from b])
  rcases hg with rfl|hg
  · simp [bit,beta9] at b
  obtain ⟨n,t⟩ := beta9_ok b
  exact priced9 (n:=n) (geo i j k hi hj hk q) (Or.inr (hg i j k hi hj hk q))
    fun _ _ _ u v w => eight9_ok t u v w

end
end T31.Node
