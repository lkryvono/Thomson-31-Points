module
public import T31.Pilot.Agenda

/-!
`OnePrice i d init` says that the prices of the stars hold for every hull in the class with the number `i`.
-/

@[expose] public section
noncomputable section
namespace T31.Solve
open CaseGeometry Assembly Search Search.Surface Search.Packed Search.Packed.Pilot
set_option Elab.async false
set_option maxHeartbeats 1200000
def OnePrice (i : Nat) (d : Offer) (init : P.Entry → Prop) : Prop :=
  ∀ {Y : Config} (A : Faceted Y), Actual A → Census.index A = i →
    StarPrice A (decode i) (fun ask => ask d) init

theorem retarget {i : Nat} {d : Offer} {init init' : P.Entry → Prop}
    (carry : ∀ {p}, init p → init' p)
    (rates : OnePrice i d init)
    {Y : Config} (A : Faceted Y) (act : Actual A)
    (eq : classOf A.atlas=decode i) :
    StarPrice A (decode i) (fun ask => ask d) init' := by
  let code := fun v : Tables31 => v.d4+32*(v.d7+32*v.d8)
  have he : ∀ n : Nat, code (decode n) = n := by
    intro n
    unfold code decode
    dsimp only
    omega
  have num : Census.index A = i :=
    (he _).symm.trans ((congrArg code ((atIndex act).symm.trans eq)).trans (he i))
  obtain ⟨charge,p,fees,ok⟩ := rates A act num
  exact ⟨charge,p,carry fees,ok⟩

theorem freeCons {x : ClassCheck} {xs : List ClassCheck} (h : x.faces) (tail : Prices16 xs) :
    Prices16 (x::xs) := by
  intro y hy
  rcases List.mem_cons.mp hy with rfl|e
  · exact h
  · exact tail _ e
theorem freeNil : Prices16 [] := by intro x e; cases e
end T31.Solve
end
