module
public import T31.WordPool
public import T31.Settlement
public import T31.Guide13

@[expose] public section
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
open T31 T31.Words T31.CaseGeometry T31.Slip G16.Orbit
namespace G16.Production
noncomputable section

def look (p : Pool) (a x n : ℕ) :=
  T31.Lanes.every (fun i => p.matching (Speed.field a 16 i) (Speed.field x 200 i)) n
def Links (p : Pool) (rows : Blocks) :=
  ∀ w, posted rows w → ∃ j, p.matching j w = true
theorem hit {p : Pool} {a x n : ℕ} (h : look p a x n = true) : Links p [(x,n)] := by
  intro w e
  obtain ⟨r,m,i,s,rfl⟩ := e
  rw [List.mem_singleton] at m
  subst r
  exact ⟨Speed.field a 16 i, T31.Lanes.all_true h _ s⟩
theorem joinRows {p : Pool} {a b : Blocks} (x : Links p a) (y : Links p b) : Links p (a++b) := by
  rintro w ⟨r,h,e⟩
  rcases List.mem_append.mp h with u|u
  · exact x w ⟨r,u,e⟩
  · exact y w ⟨r,u,e⟩

theorem quote {p : Pool} {g : Group} (h : p.Tied g 0 p.size)
    {s : Sheet} (t : s.Verified) (u : Links p s.words) {w : ℕ} (e : posted s.words w) :
    ∃ j<p.size, p.matching j w = true ∧ (g j).Valid ∧
      10*(raw w:ℤ)+s.low (center w) ≤ (g j).score := by
  obtain ⟨j,q⟩ := u w e
  have v := q
  simp only [Pool.matching,Bool.and_eq_true,Nat.blt_eq,Nat.beq_eq] at v
  obtain ⟨a,b,_⟩ := h j (Nat.zero_le _) v.1.1
  refine ⟨j,v.1.1,q,a,?_⟩
  have eq : score w = p.score j := by unfold score Pool.score;rw [show _root_.Speed.field w 48 3 = _ from v.2]
  rw [← b,← eq]
  exact Sheet.paid t e
end
end G16.Production

-- The local theorem audit includes private lemmas.
