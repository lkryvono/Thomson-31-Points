module
public import T31.NodeDead9
public import T31.NodeLower9
@[expose] public section
namespace T31.Node
open T31.One Lane CaseGeometry Cert Finset
noncomputable section
set_option maxHeartbeats 1500000

def pos (d : Data) (l i : ℕ) : ℝ :=
  let u := 2^l
  let k := i/u
  let a := geometry d k
  let w := geometry d (k+1)-a
  ((a + w*(i%u)/u : ℕ) : ℝ)/scale

theorem pos_base (d : Data) (i : ℕ) : pos d 0 i = (geometry d i : ℝ)/scale := by
  simp [pos,Nat.mod_one]

theorem pos_even (d : Data) (l i : ℕ) : pos d (l+1) (2*i) = pos d l i := by
  dsimp only [pos]
  rw [pow_succ',Nat.mul_div_mul_left _ _ (by decide : 0<2),Nat.mul_mod_mul_left]
  rw [← Nat.mul_assoc,Nat.mul_comm _ 2,Nat.mul_assoc,Nat.mul_div_mul_left _ _ (by decide : 0<2)]

structure Addr where
  (l x y z : ℕ)

def axis (d : Data) (l I i : ℕ) : Segment :=
  ⟨pos d l (8*I+i), pos d l (8*I+i+1)⟩

def Addr.sub (a : Addr) (i j k : ℕ) : Addr := ⟨a.l+1, 2*a.x+i, 2*a.y+j, 2*a.z+k⟩

def bit (m i j k : ℕ) := m.testBit (81*i+9*j+k) = true
def AtMask (m : ℕ) (p : ℕ → ℕ → ℕ → Prop) :=
  ∀ i j k, i < 8 → j < 8 → k < 8 → bit m i j k → p i j k

def Safe (d : Data) (F : Surface) (T : ℝ) (a : Addr) (m : ℕ) :=
  AtMask m fun i j k => CellSafe (axis d a.l a.x i) (axis d a.l a.y j) (axis d a.l a.z k) F T

theorem empty {d F T a m} (h : Nat.beq m 0 = true) : Safe d F T a m := by
  obtain rfl := Nat.eq_of_beq_eq_true h
  intro i j k _ _ _ q
  simp [bit] at q

theorem axis_sub {d : Data} {l I i : ℕ} {x : ℝ} (p : (axis d l I i).inside x) :
    ∃ b : ℕ, b < 2 ∧ (axis d (l+1) (2*I+i/4) (2*(i%4)+b)).inside x := by
  have E : 8*(2*I+i/4)+2*(i%4) = 2*(8*I+i) := by omega
  by_cases h : x ≤ pos d (l+1) (2*(8*I+i)+1)
  · refine ⟨0,by decide,?_⟩
    dsimp only [Segment.inside,axis]
    rw [add_zero,E,pos_even]
    exact ⟨p.1,h⟩
  refine ⟨1,by decide,?_⟩
  dsimp only [Segment.inside,axis]
  rw [← Nat.add_assoc,E,show 2*(8*I+i)+1+1=2*(8*I+i+1) by omega,pos_even]
  exact ⟨(not_le.mp h).le,p.2⟩

def oct (x y z : ℕ) := 324*x+36*y+4*z

def Replicate (child : ℕ → ℕ → ℕ) :=
  ∀ p i j k a b c, i<8 → j<8 → k<8 → a<2 → b<2 → c<2 → bit p i j k →
    bit (child p (oct (i/4) (j/4) (k/4))) (2*(i%4)+a) (2*(j%4)+b) (2*(k%4)+c)

theorem by_children {child : ℕ → ℕ → ℕ} (sound : Replicate child)
    {d F T} {a : Addr} {m : ℕ}
    (h : ∀ i j k, i<2 → j<2 → k<2 → Safe d F T (a.sub i j k) (child m (oct i j k))) :
    Safe d F T a m := by
  intro i j k hi hj hk p x y z hx hy hz dom
  obtain ⟨u,hu,X⟩ := axis_sub hx
  obtain ⟨v,hv,Y⟩ := axis_sub hy
  obtain ⟨w,hw,Z⟩ := axis_sub hz
  have s := h (i/4) (j/4) (k/4) (by omega) (by omega) (by omega)
  exact s _ _ _ (by omega) (by omega) (by omega) (sound m i j k u v w hi hj hk hu hv hw p) x y z X Y Z dom

def included (m a f z b : ℕ) := Nat.beq (m &&& (a ||| f ||| z ||| b)) m

theorem combine {d F T r m a f z b} (inc : included m a f z b = true)
    (u : Safe d F T r a) (v : Safe d F T r f) (w : Safe d F T r z) (q : Safe d F T r b) :
    Safe d F T r m := by
  intro i j k hi hj hk p
  have h := congrArg (fun t : ℕ => t.testBit (81*i+9*j+k)) (Nat.eq_of_beq_eq_true inc)
  unfold bit at p
  simp only [Nat.testBit_and,Nat.testBit_or,p,Bool.true_and,Bool.or_eq_true] at h
  rcases h with ((A|B)|C)|D
  · exact u i j k hi hj hk A
  · exact v i j k hi hj hk B
  · exact w i j k hi hj hk C
  · exact q i j k hi hj hk D

structure Span9 where
  (lo hi : ℕ)

def Span9.fits (p : Span9) (d : Data) (i j : ℕ) : Prop :=
  p.lo<p.hi ∧ p.hi ≤ 22 ∧ geometry d p.lo ≤ Cert.lo d (dir d i j/2) ∧
  Cert.hi d (dir d i j/2) ≤ geometry d p.hi

theorem adjacent (r : ℕ → ℝ) {x : ℝ} {a b : ℕ} (ab : a < b) (h : r a ≤ x) (q : x ≤ r b) :
    ∃ i, a ≤ i ∧ i < b ∧ r i ≤ x ∧ x ≤ r (i+1) := by
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases g : r b ≤ x
    · exact ⟨b,by omega,by omega,g,q⟩
    obtain ⟨i,u,v,s,t⟩ := ih (lt_of_le_of_ne (by omega) (by intro e;rw [e] at h; contradiction)) (not_le.mp g).le
    exact ⟨i,u,by omega,s,t⟩

theorem Span9.locate {p : Span9} {d : Data} {i j : ℕ} {x : ℝ} (h : p.fits d i j)
    (e : InEdge d i j x) :
    ∃ n, p.lo ≤ n ∧ n < p.hi ∧ (axis d 0 (n/8) (n%8)).inside x := by
  have a : pos d 0 p.lo ≤ x := by
    rw [pos_base]
    exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr h.2.2.1) scale_pos.le).trans e.1
  have b : x ≤ pos d 0 p.hi := by
    rw [pos_base]
    exact e.2.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr h.2.2.2) scale_pos.le)
  obtain ⟨n,l,u,t⟩ := adjacent _ h.1 a b
  refine ⟨n,l,u,?_⟩
  dsimp only [axis,Segment.inside]
  rw [Nat.div_add_mod]
  exact t

def Roots (s t u : Span9) (mask : ℕ → ℕ → ℕ → ℕ) :=
  ∀ i j k, s.lo ≤ i → i < s.hi → t.lo ≤ j → j < t.hi → u.lo ≤ k → k < u.hi →
    bit (mask (i/8) (j/8) (k/8)) (i%8) (j%8) (k%8)

theorem face_of_roots {d : Data} {f : ℕ} {T : ℤ} {s t u : Span9} {mask : ℕ → ℕ → ℕ → ℕ}
    (sx : s.fits d f 0) (sy : t.fits d f 1) (sz : u.fits d f 2) (h : Roots s t u mask)
    (p : ∀ i j k, i<3 → j<3 → k<3 → Safe d (billP d f) (T/scale) ⟨0,i,j,k⟩ (mask i j k)) :
    FaceBound d f T := by
  intro x y z hx hy hz dom
  obtain ⟨i,a,b,X⟩ := Span9.locate sx hx
  obtain ⟨j,c,e,Y⟩ := Span9.locate sy hy
  obtain ⟨k,g,l,Z⟩ := Span9.locate sz hz
  have U := sx.2.1
  have V := sy.2.1
  have W := sz.2.1
  exact p (i/8) (j/8) (k/8) (by omega) (by omega) (by omega)
    _ _ _ (by omega) (by omega) (by omega) (h i j k a b c e g l) x y z X Y Z dom

end
end T31.Node
