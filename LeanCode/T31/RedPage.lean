module
public import T31.RedGate
@[expose] public section
noncomputable section
namespace G16.Red
open Trial Lanes
abbrev VertexCheck := CornerKey → Bool
abbrev ReadCheck := Tape → Nat → Bool
structure Checked (read : ReadCheck) (p : VertexCheck) (d : Tape)
    (m a : Nat → Nat) (r : Nat) (c : Points) : Prop where
  loc : All (read d) 0 d.count
  up : All d.above 0 d.count
  cv : All (bill d m a) 0 d.count
  tag : All d.labels 0 d.count
  sent : All (sends d a r) 0 d.count
  pt : All (fun i => p (c.cache.point i)) 0 c.cache.size
  ptr : All (c.refs d) 0 d.count
variable (read : ReadCheck) (p : VertexCheck) (s : Program)
def Row (i j k : Nat) :=
  ∃ (d : Tape) (m a : Nat → Nat) (r : Nat) (c : Points) (loc : Nat),
    Checked read p (s.choose d) m a r c ∧ (s.choose d).target s.T loc i j k = true
def Patch (l n : Nat) := ∀ i, l≤i → i<l+n →
    Row read p s ((i/s.g.size)/s.g.size) ((i/s.g.size)%s.g.size) (i%s.g.size)
def Full := Patch read p s 0 (s.g.size*s.g.size*s.g.size)
variable {read p s}
theorem patch {l n : Nat} (d : Tape) (m a : Nat → Nat) (r : Nat) (c : Points) (addr : Nat → Nat)
    (h : Checked read p (s.choose d) m a r c) (u : All (s.atRow d addr) l n) :
    Patch read p s l n :=
  fun i b e => ⟨d,m,a,r,c,addr i,h,u.get i b e⟩
theorem concat {l n m : Nat} (h : Patch read p s l n) (k : Patch read p s (l+n) m) :
    Patch read p s l (n+m) := by
  intro i b e
  by_cases z : i<l+n
  · exact h i b z
  · exact k i (by omega) (by omega)
end G16.Red
