module
public import T31.Pilot.G2Post
@[expose] public section
noncomputable section
namespace G16.Bridge.Check
open T31 T31.Words T31.Slip T31.Face T31.CaseGeometry T31.Assembly T31.Rims T31.Census Finset
open T31.Search.Surface.Invoice Production Receipt31
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 22000

def paidRoll : List Approved := Receipt31.main ++ Receipt31.sw ++ Receipt31.unshifted
def Denied (s : Approved) : Prop :=
  ∀ {Y : Config} (A : Faceted Y), Actual A → s.val.key=index A →
    s.val.net<0 → ∃ p, InBook A s.val p
def Refuted (book : List Approved) : Prop := ∀ s ∈ book, Denied s

theorem ignore {s : Approved} (h : 0≤s.val.net) : Denied s := by
  intro Y A a k p
  exact False.elim (h.not_gt p)
theorem deny {s : Approved} (p : Present s.val.key (strict s.val) s.val.words) :
    Denied s := by
  intro Y A a k _
  exact matched a p k
theorem refutations {a b : List Approved} (l : Refuted a) (r : Refuted b) :
    Refuted (a++b) := by
  intro s h
  rcases List.mem_append.mp h with u|u
  · exact l s u
  · exact r s u
theorem alone {s : Approved} (h : Denied s) : Refuted [s] := by
  intro v g
  rwa [List.mem_singleton.mp g]

theorem dismiss {xs : Registry} (e : xs.map Contract.s=Receipt31.main)
    (h : Refuted Receipt31.main) : Dismiss xs := by
  intro Y A a c hc
  exact h c.s (e ▸ List.mem_map_of_mem hc) A a

def First (key : ℕ) (M : Menu) (l : ℕ) :=
  ∀ (xs : Registry), xs.map Contract.s=paidRoll →
  ∀ {Y : Config} (A : Faceted Y), Actual A → index A=key →
    ∃ p, (0<M.B l ∧ Billed A xs p (M.B l)) ∧ ∀ i, ∃ w v, Seen A i w v ∧ Angles M l w (p i)

variable {key l : ℕ} {M : Menu}
theorem first {s : Approved} (m : s ∈ paidRoll)
    (k : s.val.key=key) (e : s.val.net=(M.B l : ℤ)) (u : 0<M.B l)
    (p : Present s.val.key (strict s.val) s.val.words)
    (t : Rates M l (strict s.val) s.val.words) : First key M l := by
  intro xs h Y A a idx
  rw [← h] at m
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp m
  have b := k.trans idx.symm
  choose w x v post seen link using p A a b
  refine ⟨fun i => c.s.val.fee (w i),⟨u,.inl ⟨c,hc,b,e,?_⟩⟩,?_⟩
  · intro i
    refine ⟨_,_,_,post i,⟨(link i).1.1.symm.trans (seen i).mid,?_⟩,rfl,seen i,(link i).1⟩
    intro g
    have d : strict c.s.val=true := by
      unfold strict
      cases z : c.s.val.shift with
      | none => exact False.elim (g z)
      | some _ => rfl
    exact ⟨_,transplant a (seen i) (d ▸ link i)⟩
  · intro i
    refine ⟨_,_,seen i,carry (link i).1 ?_ ?_⟩
    · have := (seen i).num
      have := a.max i
      omega
    · dsimp only
      rw [← earned]
      exact t _ (post i)

theorem fold {s : Confirmed} (m : s ∈ fp)
    (k : s.val.key=key) (e : s.val.net=(M.B l : ℤ)) (u : 0<M.B l)
    (p : Present s.val.key true s.val.words)
    (t : Rates M l true s.val.words) : First key M l := by
  intro xs h Y A a idx
  have b := k.trans idx.symm
  choose w x v post seen link using p A a b
  have view i := transplant a (seen i) (link i)
  exact ⟨fun i => charge (w i),⟨u,.inr ⟨s,m,b,e,fun i => ⟨_,_,post i,view i,rfl⟩⟩⟩,
    fun i => ⟨_,_,view i,t _ (post i)⟩⟩

def Total (key : ℕ) (M : Menu) :=
  ∀ xs : Registry, xs.map Contract.s=paidRoll → Collected xs key M
theorem total (x : First key M 1) (y : First key M 2) (z : First key M 3) : Total key M := by
  intro xs h Y A a idx
  obtain ⟨p,hp,tp⟩ := x xs h A a idx
  obtain ⟨q,hq,tq⟩ := y xs h A a idx
  obtain ⟨r,hr,tr⟩ := z xs h A a idx
  refine ⟨fun l => if l=1 then p else if l=2 then q else r,?_,?_⟩
  · intro l pos hi
    interval_cases l
    · exact hp
    · exact hq
    · exact hr
  · intro l pos hi
    interval_cases l
    · exact tp
    · exact tq
    · exact tr

end G16.Bridge.Check
end
