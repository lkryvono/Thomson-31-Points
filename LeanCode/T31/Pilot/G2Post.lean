module
public import T31.Pilot.G2Mark
public import T31.Pilot.Cover
@[expose] public section
noncomputable section
namespace G16.Bridge.Check
open T31 T31.Words T31.Slip T31.Face T31.CaseGeometry T31.Assembly T31.Rims T31.Census Finset
open T31.Search.Surface.Invoice Production Receipt31
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 22000

variable {D : Atlas} {h : Bool} {rows : Blocks} {x y key j : ℕ}

def Prints (D : Atlas) (h : Bool) (rows : Blocks) (mask : ℕ) :=
  ∀ j, mask.testBit j=true → ∃ w, posted rows w ∧ Matched h (D.row j) w

theorem leaf (data n hints : ℕ) (g : stamp D h data hints n=x) :
    Prints D h [(data,n)] x := by
  intro j b
  rw [← g] at b
  obtain ⟨i,l,p⟩ := stamped b
  exact ⟨_,⟨_,List.mem_singleton_self _,i,l,rfl⟩,p⟩

theorem appendPages {a b : Blocks} {z : ℕ}
    (l : Prints D h a x) (r : Prints D h b y) (e : x ||| y = z) :
    Prints D h (a++b) z := by
  intro j u
  rw [← e,Nat.testBit_or] at u
  rcases Bool.or_eq_true_iff.mp u with v|v
  · obtain ⟨w,⟨d,m,t⟩,p⟩ := l j v
    exact ⟨w,⟨d,List.mem_append_left _ m,t⟩,p⟩
  · obtain ⟨w,⟨d,m,t⟩,p⟩ := r j v
    exact ⟨w,⟨d,List.mem_append_right _ m,t⟩,p⟩

def Present (key : ℕ) (h : Bool) (rows : Blocks) :=
  ∀ {Y : Config} (A : Faceted Y), Actual A → key=index A → ∀ i,
    ∃ w x v, posted rows w ∧ Seen A i x v ∧ Matched h x w

theorem present (u : Universal D) (p : Prints D h rows x)
    (e : required D key &&& x = required D key) : Present key h rows := by
  intro Y A a k i
  obtain ⟨j,v,s,b⟩ := hit u a i
  rw [← k] at b
  have t := congrArg (fun z : ℕ => z.testBit j) e
  rw [Nat.testBit_and,b,Bool.true_and] at t
  obtain ⟨w,post,m⟩ := p j t
  exact ⟨w,_,v,post,s,m⟩

variable {Y : Config} {A : Faceted Y} {s : Sheet}

theorem matched (a : Actual A) (p : Present s.key (strict s) s.words)
    (k : s.key=index A) :
    ∃ price, InBook A s price := by
  choose w x v post seen link using p A a k
  refine ⟨fun i => s.fee (w i),fun i => ⟨_,_,_,post i,?_,rfl,seen i,(link i).1⟩⟩
  refine ⟨(link i).1.1.symm.trans (seen i).mid,fun b => ⟨_,transplant a (seen i) ?_⟩⟩
  have e : strict s=true := by
    unfold strict
    cases h : s.shift with
    | none => exact False.elim (b h)
    | some _ => rfl
  exact e ▸ link i

theorem mirrorIndex {d k z : ℕ} (a : d≤4) (m : k<d+4) (l : z<d+4) (r : Bool) :
    d+3-((d+3-k+(bif !r then d+4-z else z))%(d+4)) =
    (k+(bif r then d+4-z else z))%(d+4) := by
  interval_cases d <;> cases r <;> simp only [Bool.not_true,Bool.not_false,cond_false,cond_true] <;> omega

theorem carry {M : Menu} {l w c : ℕ} (s : Corresponds x w) (b : center x ≤ 4)
    (t : Angles M l w c) : Angles M l x c := by
  intro k hk r
  obtain ⟨e,rev,a⟩ := s
  let i := bif rev then center x+3-k else k
  let u := bif rev then !r else r
  have lti : i<center w+4 := by unfold i; cases rev <;> simp only [cond_false,cond_true] <;> omega
  have f : G16.Bridge.turned w i u = G16.Bridge.turned x k r := by
    unfold G16.Bridge.turned
    dsimp only
    rw [← e]
    apply T31.Search.Surface.Invoice.numeral_ext
    intro z lz
    rw [a _ (Nat.mod_lt _ (by omega))]
    unfold i u
    cases rev
    · rfl
    · simp only [cond_true,mirrorIndex b hk lz]
  have ok := t i lti u
  rwa [← e,f] at ok

end G16.Bridge.Check
end
