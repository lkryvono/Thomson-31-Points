module
public import T31.RootInvoice
@[expose] public section
noncomputable section
namespace T31.Search.Surface.Invoice
open T31.CaseGeometry Finset Packed Packed.Star T31.Words
open scoped Classical
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000

structure Menu where
  B : Nat → Nat
  fee : Nat → Nat → Nat → Nat

def Menu.account (a : Menu) (t : Tables31) : Tariff.Book :=
  ⟨fun l => bif Nat.beq l 0 then scaled (a.B 1) else a.B l,
   fun l site h w => bif Nat.beq l 0 then
    rootCost (center t) (classCount t (center t)) site h w (a.fee 1 h w)
   else a.fee l h w⟩

abbrev Charges := Nat → Hull27.Label → Nat
def Menu.Funded (a : Menu) (p : Charges) :=
  ∀ l, 0<l → l<4 → 0<a.B l ∧ ∑ i,p l i ≤ a.B l
def Menu.Covers (a : Menu) (T : Target) (σ : Chart) (p : Charges) :=
  ∀ l, 0<l → l<4 → ∀ i : Fin 31, ∀ u, Cyclic T i.val u →
    a.fee l (T.deg i.val) (numeral (fun j => T.deg (u j)-3) (T.deg i.val)) ≤ p l (σ i)
def Menu.Ready (a : Menu) (T : Target) (t : Tables31) :=
  ∀ l, l<4 → 0<(a.account t).B l ∧ ∃ order p,
    (a.account t).full t T order p l ∧ ∑ i,p i ≤ (a.account t).B l

theorem monotone {r b site h w x y : Nat} (e : x≤y) :
    rootCost r b site h w x ≤ rootCost r b site h w y := by
  have a : scaled x≤scaled y := Nat.mul_le_mul_left _ e
  have c := Nat.mul_le_mul_left b a
  simp only [rootCost]
  split_ifs <;> first | exact le_rfl | exact a | exact c | exact Nat.div_le_div_right c

variable {A : Hull27.Atlas} {t : Tables31} {σ : Chart} {a : Menu} {p : Charges}
    {seed : Hull27.Label} {v : Nat → Hull27.Label}

theorem render (g : Ground A t) (q : Numbered A seed (center t) σ v)
    (h : a.Funded p) (e : Favorable A (center t) (fun i => scaled (p 1 i)) seed)
    (applies : a.Covers (g.target σ) σ p) : a.Ready (g.target σ) t := by
  intro l hl
  by_cases z : l=0
  · subst l
    obtain ⟨pos,upper⟩ := h 1 (by decide) (by decide)
    refine ⟨Nat.mul_pos (by decide : 0<840) pos,σ,
      weighted A (center t) (fun i => scaled (p 1 i)) seed,?_,?_⟩
    · intro i u cy
      have l := applies 1 (by decide) (by decide) i u cy
      have r := isWeighted g q e.1 i.isLt cy (p 1)
      rw [pt_def σ i.isLt] at r
      exact (monotone l).trans_eq r
    · apply e.2.trans
      simp only [scaled,←Finset.mul_sum]
      exact Nat.mul_le_mul_left 840 upper
  · have f : Nat.beq l 0=false := Bool.eq_false_iff.mpr (fun x => z (Nat.beq_eq.mp x))
    obtain ⟨pos,upper⟩ := h l (by omega) hl
    refine ⟨?_,σ,p l,?_,?_⟩
    · simpa only [Menu.account,f,cond_false] using pos
    · intro i u c
      simpa only [Menu.account,f,cond_false] using applies l (by omega) hl i u c
    · simpa only [Menu.account,f,cond_false] using upper

variable {T : Target}
theorem initial (h : a.Ready T t) :
    P.PriceOK (allows t T) (fun k v => (a.account t).test k v = true) := by
  apply Words.prices
  intro l hl
  obtain ⟨pos,o,u,good,z⟩ := h l hl
  refine ⟨⟨_,o,u,pos,?_⟩,z⟩
  intro i q v e y
  obtain ⟨x,w,f,g,cy,bf,bg,H,rfl⟩ := e
  have d := Tariff.decode t i.val (numeral w (T.deg i.val)) hl bf bg (T.degrees _ i.isLt)
  dsimp only at d
  obtain ⟨e0,e1,e2,e3,e4,e5⟩ := d
  change (a.account t).test _ v = true at y
  unfold Tariff.Book.test at y
  dsimp only at y
  rw [e0,e1,e2,e3,e4,e5] at y
  have r := Tariff.arrived cy.1.bound H y
  rw [Nat.one_mul,Nat.zero_add,Nat.ble_eq] at r
  exact r.trans (Nat.mul_le_mul_left _ (good i x cy))
end T31.Search.Surface.Invoice
end
