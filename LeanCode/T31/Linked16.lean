module
public import T31.Cash16
public import T31.Windows16

@[expose] public section
set_option maxRecDepth 8192
namespace T31.Axes
open Rims Outer Face Lanes
noncomputable section

def point (N j k : ℕ) := value (coordInt N j k)
def floor (N b j : ℕ) := point N j (lowerIndex b j)
def ceil (N b j : ℕ) := point N j (upperIndex b j)
def mid (N D b j : ℕ) := (Lanes.strip N D b j).cell

/-- One check for every axis segment, with the original root branch. -/
def physical (T : Outer.Table) (L : Radius) (g : Grid) (k z N D b j : ℕ) (q : Partition) :=
  which g k z && inBounds N b j &&
  T.endpoint L z (tip16 (Lanes.pos N j (lowerIndex b j))) &&
  T.endpoint L z (tip16 (Lanes.pos N j (upperIndex b j))) &&
  q.check (field T L z (mid N D b j)) (floor N b j) (ceil N b j)

def pricesAt (f : Bool) (N W x j : ℕ) (p : RP) (d : ℕ) :=
  paid p (coordInt N j d) (pay f N W x j d)
def funds (f : Bool) (N D W x b j : ℕ) (q : Partition) (p : RP) :=
  pricesAt f N W x j p (lowerIndex b j) &&
  pricesAt f N W x j p (upperIndex b j) &&
  q.check (costs p (mid N D b j)) (floor N b j) (ceil N b j)
def angular (W x j : ℕ) := (wtAt W x j:ℝ) / P16.S

theorem angular_weight (W x j : ℕ) : P16.S * angular W x j = wtAt W x j := by
  rw [angular,mul_div_cancel₀ _ P16.pos.ne']

variable {T : Outer.Table} {L : Radius} {g : Grid} {f : Bool} {N D W x b j k z : ℕ}
    {q : Partition} {p : RP}
theorem linear (cert : Outer.verify T.h T.raw = true)
    (geom : physical T L g k z N D b j q = true) (pay : funds f N D W x b j q p = true) :
    Line f N D W b x j ((T.c L).branch z (unitJet p) (angular W x j)) := by
  simp only [physical,Bool.and_eq_true] at geom
  simp only [funds,Bool.and_eq_true] at pay
  obtain ⟨⟨⟨⟨_,bounds⟩,a⟩,c⟩,h⟩ := geom
  have good := inBounds_ok bounds
  have positive : ∀ r ∈ Lanes.span N b j, 0<r :=
    fun r hr => (by norm_num : (0:ℝ)<0.5).trans_le (good.2 hr).1
  refine ⟨good.1,good.2,fun r hr => (T.c L).branch_at _ _ (positive _ hr) (unitAt _ _),?_,?_,?_,
    angular_weight ..⟩
  · intro r hr
    apply range cert h pay.2 (positive _ hr)
    · rw [floor,point,real_value];exact hr.1
    · rw [ceil,point,real_value];exact hr.2
  · intro t ht
    have e := positive _ (ht.mem bounds)
    rcases ht with rfl|rfl
    · exact node16 cert a e _ _
    · exact node16 cert c e _ _
  · intro t ht
    rcases ht with rfl|rfl
    · exact paid_ok pay.1.1
    · exact paid_ok pay.1.2

structure PhysicalLabel (s : Scheme) (W x j z : ℕ) (p : RP) : Prop where
  wt : (wtAt W x j:ℝ) = (s.W x (s.code x j/9):ℝ)
  tr : ∀ r, Coeff.applies z r →
    p.atR r = s.T x (s.code x j%9) r - (s.W x (s.code x j/9):ℝ)*1.12

theorem actual {s : Scheme} (pr : s.p = (T.c L).price)
    (geom : physical T L g k z N D b j q = true)
    (label : PhysicalLabel s W x j z p) {r : ℝ} (m : r ∈ g.piece k) :
    P16.Fits ((T.c L).branch z (unitJet p) (angular W x j)) s.p (s.W x) (s.T x) (s.code x j) r := by
  simp only [physical,Bool.and_eq_true] at geom
  have ap := which_ok geom.1.1.1.1 m
  rw [pr]
  exact ⟨(T.c L).branch_matches _ _ ap,(angular_weight W x j).trans label.wt,
    (unit_v p r).trans (label.tr _ ap)⟩

end
end T31.Axes
