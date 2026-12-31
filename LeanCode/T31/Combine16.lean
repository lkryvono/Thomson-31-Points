module
public import T31.Certificates.Raw.Raw16

@[expose] public section
namespace T31.Lanes
open Speed
set_option maxRecDepth 8192
noncomputable section

theorem ofAll {n : ℕ} {p : ℕ → Bool} (h : ∀ i<n, p i=true) : every p n = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [every,Bool.and_eq_true]
    exact ⟨ih (fun _ z => h _ (by omega)),h _ (by omega)⟩

def slabTree (m R I : ℕ) := Tree.sparse m R I (.split (fun _ => .close))

theorem joinSparse {f : Bool} {a : Tile} {W n T m R I : ℕ}
    (h : (header f a.N W n T && bank f W) = true)
    (v : vAll a.N a.V = true)
    (l : every (lossCheck f a.N a.D W a.B) 9 = true)
    (g : routeOK n T (verdict f W a 8 n T) m R I = true)
    (c : (header f a.N W m R && every (fun k => Nat.beq (verdict f W a k m R) (F.high m)) 8) = true) :
    (slabTree m R I).check f W a 8 n T = true := by
  rw [slabTree,Tree.check,Bool.and_eq_true,Bool.and_eq_true,Tree.check,Bool.and_eq_true]
  rw [Bool.and_eq_true] at c
  rw [Bool.and_eq_true] at h
  refine ⟨⟨?_,g⟩,rfl,ofAll ?_⟩
  · simp only [basics,Bool.and_eq_true]
    exact ⟨⟨⟨h.1,h.2⟩,v⟩,all_true l 8 (by decide)⟩
  · intro k hk
    rw [Tree.check,Bool.and_eq_true]
    simp only [basics,Bool.and_eq_true]
    exact ⟨⟨⟨⟨c.1,h.2⟩,v⟩,all_true l k (by omega)⟩,all_true c.2 k hk⟩

theorem joinClose {f : Bool} {a : Tile} {W n T : ℕ}
    (h : (header f a.N W n T && bank f W) = true)
    (v : vAll a.N a.V = true)
    (l : lossCheck f a.N a.D W a.B 8 = true)
    (g : Nat.beq (verdict f W a 8 n T) (F.high n) = true) :
    Tree.close.check f W a 8 n T = true := by
  rw [Tree.check,Bool.and_eq_true,basics,Bool.and_eq_true,Bool.and_eq_true]
  exact ⟨⟨⟨h,v⟩,l⟩,g⟩
end
end T31.Lanes
