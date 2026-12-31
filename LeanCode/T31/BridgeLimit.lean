module
public import T31.Toured13
@[expose] public section
noncomputable section
namespace G16.Bridge
open T31 T31.Words T31.CaseGeometry T31.Face T31.Slip T31.Assembly T31.Rims T31.Census T31.Redis Ledger15 Finset
open T31.Slip.Sheet Production Receipt31
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 22000
variable {Y : Config} {A : Faceted Y} {p : T31.Label → ℕ}
    {s : Sheet} {d : Palette} {roof : Shelf} {co : Contract}

theorem closeSheet (g : Ready31 A) (hy : minimizes Y) (hi : ∀ i, deg A i ≤ 8)
    (lo : (eight A).card ≤ 1) (k : s.key=index A) (ok : s.Verified)
    (P : Words.Plan) (valid : P.Valid A) (base : (s.base:ℝ) ≤ 2*Fix.sc*P.p.base)
    (w : T31.Label → ℕ) (a : ∀ i, posted s.words (w i))
    (b : ∀ i, s.Match A i (w i)) (c : ∀ i, p i=s.fee (w i))
    (step : ∀ i, 10*(raw (w i):ℝ) + (s.low (color A i):ℝ) ≤ P.bill A i) :
    (∑ i, (p i:ℤ)) ≤ s.net := by
  have f := sum_le_sum (s:=univ) (fun i _ => step i)
  rw [sum_add_distrib,← mul_sum] at f
  have z := ok.funds
  unfold Budget at z
  rw [k,billed g hi lo] at z
  have r1 := Int.cast_le (R:=ℝ) |>.mpr z
  push_cast at r1
  have r2 := (Words.Plan.hull g valid).trans (Words.Plan.ceiling hy)
  unfold Words.Plan.upper at r2
  have r3 : (∑ i, (raw (w i):ℝ)) ≤ (s.gross:ℝ) := by
    linarith only [r1,r2,f,base]
  have r4 : (∑ i, (raw (w i):ℤ)) ≤ s.gross := by exact_mod_cast r3
  have ch := ok.changes
  unfold Change at ch
  unfold Sheet.fee at c
  cases m : s.shift with
  | none =>
    simp only [m] at ch c
    simp only [c]
    exact r4.trans_eq ch
  | some d =>
    simp only [m] at ch c
    obtain ⟨proof,allow,last⟩ := ch
    simp only [supports,List.all_eq_true,List.mem_range,decide_eq_true_eq,k] at allow
    have pr := (palette_color g hi lo).range
    have pal : d.Palette A (color A) 1 := by
      refine ⟨palette_color g hi lo,fun i => (allow _ (pr i)).2 (at_i g hi lo i),?_⟩
      intro j
      by_cases q : j<5
      · have d0 := (allow j q).1
        rwa [counts_eq g hi lo _ q] at d0
      · have z0 (i) : j ≠ color A i := by have := pr i; omega
        simp [mult,one,z0]
    rw [k,billed g hi lo] at last
    apply le_trans _ ((Data.at_most (raw:=fun i => raw (w i)) g pal proof r4).trans_eq last)
    apply sum_le_sum
    intro i _
    have good := any_word ok.slips (a i)
    simp only [test,m] at good
    rw [c i]
    obtain ⟨_,see⟩ := (b i).2 (by rw [m]; simp)
    exact le_sub_iff_add_le.mpr (shift_at good see).2

theorem limit (tours : Tours) (a : Sectors d roof co.b co.d.stock)
    (act : Actual A) (key : co.s.val.key=index A) (funds : Funded co)
    (t : Listing d A co p) :
    (∑ i, (p i:ℤ)) ≤ co.s.val.net := by
  let P := t.args.plan A (table co.s.val.key)
  have valid : P.Valid A := t.args.sound A _ (correct _)
  have base : (co.s.val.base:ℝ) ≤ 2*Fix.sc*P.p.base := by
    have e : co.s.val.base = baseOf co.s.val.key := of_decide_eq_true funds.base
    rw [e]
    exact (baseline _).le
  choose w here seen fee path using t.stars
  apply closeSheet act.ready act.minimal act.max act.eight key funds.cert.terms P valid base w here seen fee
  intro i
  obtain ⟨j,hj,m,⟨opts,check⟩,le⟩ := quote funds.cert.paths funds.cert.terms
    funds.cert.matchesWord (here i)
  obtain ⟨v,k,rev,wh,sch⟩ := path i j hj m
  rw [(seen i).1] at le
  exact credit sch a funds.cert.lines (sound funds.cert.prices) act t.price
    (tours _ _ _ act.ready wh k rev) check le

theorem counts : CountsGoal := by
  intro D xs tours g negative paid al Y A act r m pos same
  have a : lineKey r ∈ (xs.map Contract.s).map aligned := by
    rw [show (xs.map Contract.s).map aligned = _ from al]
    exact List.mem_map_of_mem m
  obtain ⟨s,u,eq⟩ := List.mem_map.mp a
  obtain ⟨c,ok,rfl⟩ := List.mem_map.mp u
  obtain ⟨key,cost⟩ := Prod.mk.inj eq
  have k := key.trans same
  obtain ⟨p,⟨t⟩⟩ := negative A act _ ok k (by omega)
  obtain ⟨_,h⟩ := g _ ok
  have step := limit tours h act k (paid c ok) t
  refine ⟨fun i => 10*p i,?_⟩
  simp only [Nat.cast_mul,Nat.cast_ofNat,← Finset.mul_sum]
  omega

theorem loaded : SearchGoal := by
  intro D xs key a tours covers geo pos paid f Y A act e t
  obtain ⟨p,inputs,reads⟩ := pos A act e
  refine ⟨p,?_,fun M m g σ => covers A a p act.ready reads M m t g σ⟩
  intro l hl m
  obtain ⟨z,route⟩ := inputs l hl m
  refine ⟨z,?_⟩
  rcases route with ⟨c,hc,k,v,⟨q⟩⟩|⟨s,_,k,v,q⟩
  · obtain ⟨_,h⟩ := geo _ hc
    exact_mod_cast (limit tours h act k (paid c hc) q).trans_eq v
  · exact_mod_cast (Folded.limit act.ready act.minimal act.bounds act.max act.eight k s.2 f q).trans_eq v
end G16.Bridge
end
