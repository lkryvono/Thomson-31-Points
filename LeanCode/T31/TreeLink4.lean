module
public import T31.LinkBase4

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One
open Cert Finset CaseGeometry
noncomputable section

variable {Y : Config} {A : Faceted Y}
open Cert.Net (E endV unordered Carries Inside)

def Corners (A : Faceted Y) (a b c d : Label) : Prop :=
  c ≠ d ∧ {a,b,c} ∈ A.tiles ∧ {a,b,d} ∈ A.tiles
def IsRoot (A : Faceted Y) (σ : Equiv.Perm Label) (e : ℕ) :=
  ∀ i : E, Corners A (σ (endV e i 0)) (σ (endV e i 1)) (σ (endV e i 2)) (σ (endV e i 3))
def Relabel (A : Faceted Y) (ρ : Equiv.Perm Label) (B : Faceted (Y ∘ ρ)) :=
  ∀ i j k, {ρ i,ρ j,ρ k} ∈ A.tiles → {i,j,k} ∈ B.tiles

theorem swap_iff (a b c d : Label) :
    unordered a b c d = true ↔ (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  simp [unordered]
theorem u_map {a b c d : Label} (σ : Label → Label) (h : unordered a b c d = true) :
    unordered (σ a) (σ b) (σ c) (σ d) = true := by
  rcases (swap_iff ..).mp h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [swap_iff]
theorem re_corners {a b c d i j k l : Label} (t : Corners A a b c d)
    (x : unordered a b i j = true) (y : unordered c d k l = true) : Corners A i j k l := by
  rcases (swap_iff ..).mp x with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    rcases (swap_iff ..).mp y with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact t
  · exact ⟨t.1.symm,t.2.2,t.2.1⟩
  · unfold Corners;rw [Finset.insert_comm b a,Finset.insert_comm b a];exact t
  unfold Corners
  rw [Finset.insert_comm b a,Finset.insert_comm b a]
  exact ⟨t.1.symm,t.2.2,t.2.1⟩

theorem re_dist {a b i j : Label} (Y : Config) (x : unordered a b i j = true) :
    chord Y a b = chord Y i j := by
  rcases (swap_iff ..).mp x with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  exact norm_sub_rev ..

theorem re_root {σ v : Equiv.Perm Label} {e w : ℕ} {m : Equiv.Perm E}
    (root : IsRoot A σ e) (l : Carries e w v m) :
    IsRoot A (v.symm.trans σ) w ∧ lengths w Y (v.symm.trans σ) = lengths e Y σ ∘ m.symm := by
  let ρ := v.symm.trans σ
  have link (i : E) (j : ℕ) (u : Net.same e w v i (m i) j = true) :
      unordered (σ (endV e i j)) (σ (endV e i (j+1))) (ρ (endV w (m i) j)) (ρ (endV w (m i) (j+1))) = true := by
    have q := u_map (a:=v (endV e i j)) (b:=v (endV e i (j+1))) ρ u
    simpa [ρ] using q
  constructor
  · intro j
    obtain ⟨i,rfl⟩ := m.surjective j
    exact re_corners (root i) (link i 0 (l i).1) (link i 2 (l i).2)
  funext j
  obtain ⟨i,rfl⟩ := m.surjective j
  rw [Function.comp_apply,Equiv.symm_apply_apply]
  exact congrArg (· * scale) (re_dist Y (link i 0 (l i).1)).symm

def anchored (s : Stamp) (d : Data) :=
  Net.test fun i =>
    (endV s.e i 0 == (ends d i).1) && (endV s.e i 1 == (ends d i).2) &&
    unordered (endV s.e i 2) (endV s.e i 3) (labelAt d i 2) (labelAt d i 3) &&
    decide (field d i 2 < 31) && decide (field d i 3 < 31) &&
    decide (lo d i ≤ Net.lo s.b i) && decide (Net.hi s.b i ≤ hi d i)

theorem bind_stamp {s : Stamp} {d : Data} {ρ : Equiv.Perm Label} {B : Faceted (Y ∘ ρ)}
    (ok : anchored s d = true) (ht : topology d = true) (hg : Ready31 B)
    (relab : Relabel A ρ B) (a : IsRoot A ρ s.e) (b : Inside s.b (lengths s.e Y ρ)) :
    HasCode B d ∧ Box (Y ∘ ρ) d := by
  have z (i : E) := Net.test_ok ok i
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at z
  constructor
  · apply hasCode_of_flags ht hg
    intro n hn
    let i : E := ⟨n,hn⟩
    obtain ⟨⟨⟨⟨⟨⟨e0,e1⟩,o⟩,c⟩,u⟩,_⟩,_⟩ := z i
    have t := a i
    rw [e0,e1] at t
    have r := re_corners t ((swap_iff ..).mpr (Or.inl ⟨rfl,rfl⟩)) (u_map ρ o)
    exact ⟨c,u,fun h => r.1 (congrArg ρ h),relab _ _ _ r.2.1,relab _ _ _ r.2.2⟩
  apply inside_box ht
  intro n hn
  let i : E := ⟨n,hn⟩
  obtain ⟨⟨⟨⟨⟨⟨e0,e1⟩,_⟩,_⟩,_⟩,l⟩,h⟩ := z i
  have r := b i
  unfold lengths at r
  rw [e0,e1] at r
  exact ⟨(Nat.cast_le.mpr l).trans r.1,r.2.trans (Nat.cast_le.mpr h)⟩

end
end T31.One
