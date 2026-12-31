module
public import T31.TiltLink
@[expose] public section
noncomputable section
namespace T31.Trial.Stock
open Lanes Axes Speed
set_option maxRecDepth 8192
variable (s : Stock) (c : Axes.Source) (f : Bool)
def Witness (i j k : ℕ) :=
   ∃ (d : Tape) (a q : ℕ → ℕ) (loc : ℕ), (s.align f d).PaidT c a q ∧
     s.tagged f d loc i j k = true
def Proven :=
  s.g.ok = true ∧ keys f (size f) s.T = true ∧
  ∀ i<s.g.size, ∀ j<s.g.size, ∀ k<s.g.size, s.Witness c f i j k ∨ s.Slab c f i j k
variable {c f}
theorem has_keys (z : s.Proven c f) : keys f (size f) s.T = true := z.2.1
theorem all (z : s.Proven c f) {r u v : ℝ} (p : Face.P16.Domain r u v)
    (l : ℕ) (hl : l<size f) : (c.schema f s.W).proves f (row s.T l) r u v := by
  obtain ⟨i,hi,x⟩ := s.g.covered z.1 p.1
  obtain ⟨j,hj,y⟩ := s.g.covered z.1 p.2.1
  obtain ⟨k,hk,w⟩ := s.g.covered z.1 p.2.2.1
  rcases z.2.2 i hi j hj k hk with ⟨d,a,q,id,paid,h⟩|⟨d,m,id,paid,h⟩ <;>
    simp only [tagged,Bool.and_eq_true,Nat.beq_eq] at h <;>
    obtain ⟨⟨⟨g,e1⟩,e2⟩,e3⟩ := h <;>
    have goal := paid.gives g <;>
    unfold Tape.owns at goal <;>
    rw [e1,e2,e3] at goal <;>
    exact goal l hl _ x _ y _ w p
end T31.Trial.Stock
namespace G16.Red
open Trial
variable {read : ReadCheck} {p : VertexCheck} {s : Program} {c : T31.Axes.Source}
theorem witness (rd : soundRead read) (pt : soundPoint p)
    {i j k : ℕ} (h : Row read p s i j k) (t : s.Certified c) : s.stock.Witness c s.f i j k := by
  obtain ⟨d,m,a,r,q,loc,H,Z⟩ := h
  rw [Tape.target_eq] at Z
  exact ⟨(s.choose d).translate,a,rowQ (s.choose d) a r,loc,sound rd pt H c t.1 t.2.1,Z⟩
theorem complete (rd : soundRead read) (pt : soundPoint p)
    (h : Full read p s) (t : s.Certified c) : s.stock.Proven c s.f := by
  refine ⟨t.2.2.1,t.2.2.2,?_⟩
  intro i hi j hj k hk
  change i<s.g.size at hi
  change j<s.g.size at hj
  change k<s.g.size at hk
  have pos := Nat.zero_lt_of_lt hj
  have step {a b d n : ℕ} (l : a<b) (e : d<n) : a*n+d < b*n := by
    calc
      _ < a*n+n := Nat.add_lt_add_left e _
      _ = (a+1)*n := (Nat.succ_mul ..).symm
      _ ≤ _ := Nat.mul_le_mul_right _ l
  have u := h ((i*s.g.size+j)*s.g.size+k) (Nat.zero_le _) (by rw [Nat.zero_add]; exact step (step hi hj) hk)
  have div (a : ℕ) {b : ℕ} (z : b<s.g.size) : (a*s.g.size+b)/s.g.size = a := by
    rw [Nat.mul_comm,Nat.mul_add_div pos,Nat.div_eq_of_lt z,Nat.add_zero]
  have md (a : ℕ) {b : ℕ} (z : b<s.g.size) : (a*s.g.size+b)%s.g.size = b := by
    rw [Nat.mul_comm,Nat.mul_add_mod,Nat.mod_eq_of_lt z]
  rw [div _ hk,div _ hj,md _ hj,md _ hk] at u
  exact .inl (witness rd pt u t)
end G16.Red
