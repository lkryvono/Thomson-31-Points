module
public import T31.NodeLimits10
@[expose] public section
namespace T31.Node.Record
open T31.One Lane Lane.Form Cert Node10 T31.Face Est Lane.Fix
noncomputable section
set_option maxHeartbeats 670000
set_option maxRecDepth 8192

variable {d : Data} {x : ℝ} {n s t l I i r f a A C D E : ℕ}
    {lib : Tables} {pay rows : ℕ → ℕ} {rev odd long : Bool}

def Ticket (d : Data) (n s t l I r : ℕ) (rows : ℕ → ℕ) : Prop :=
  limitOK r = true ∧ (linked d n = false → bareOK r = true) ∧
  ∀ i, i<8 → 8*I+i < 22*2^l →
    ∃ k j hh u us y z Y, SpanOK d k l ∧ j<2^l ∧ 8*I+i=k*2^l+j ∧
      Samples d k l I i hh u us y z ∧
      (∀ j : Fin 17, Strided10 (Y j) (fun b => y b (index17 j)) 80) ∧
      compare d n s t k l r rows u (packedTail d Y) hh = true

theorem ticket (a : Common d n s t lib pay rows) (q : Ticket d n s t l I r rows) :
    PaidRecord d n s t l I r := by
  obtain ⟨size,bare,checks⟩ := q
  have b : basic r = true := by
    simp only [limitOK,Bool.and_eq_true] at size
    exact size.1.1.1.1.1.1
  refine ⟨fun h => bare_ok (bare h),?_⟩
  intro i hi bd
  obtain ⟨k,j,hh,u,us,y,z,Y,sp,sj,eq,samples,yp,ok⟩ := checks i hi bd
  exact ⟨(span_cell sp sj eq).1.valid,paid a sp sj eq hi (packed_valid (baseOK b))
    samples (tailPacked d n Y y yp) ok⟩

def Position (A C D E : ℕ) (g : ℕ → Way → Side) :=
  ∀ r w, Limits r w → Decodes r w (g r w) A C D E

theorem pos0 : Position 9 9 9 81 Node10.get0 := fun _ _ h => read0 h
theorem pos1 : Position 1 9 1 9 Node10.get1 := fun _ _ h => read1 h
theorem pos2 : Position 1 1 1 1 Node10.get2 := fun _ _ h => read2 h

theorem fromTicket {g : ℕ → Way → Side} (whereAt : Position A C D E g)
    (common : Common d n s t lib pay rows) (q : Ticket d n s t l I r rows)
    (edge : dir d f a = dirNo n rev) (un : long = false → linked d n = false) :
    AxisSpec10 d f a odd long (centre (slot s t rev)) A C D E
      (fun z => g z (way rev odd)) l I r :=
  axisSpec (whereAt r _ (limits q.1 rev odd)) (ticket common q) edge un

def checkedRows (fn : ℕ → ℕ → ℕ → Bool) : Tree1 → ℕ → ℕ → Bool
  | .nil,_,_ => true
  | .node r lo hi,l,I =>
    fn l I r && checkedRows fn lo (l+1) (2*I) && checkedRows fn hi (l+1) (2*I+1)

theorem checkedAxis {g : ℕ → Way → Side} (whereAt : Position A C D E g)
    (common : Common d n s t lib pay rows)
    (edge : dir d f a = dirNo n rev) (un : long = false → linked d n = false)
    (fn : ℕ → ℕ → ℕ → Bool)
    (valid : ∀ l I r, fn l I r = true → Ticket d n s t l I r rows)
    (tree : Tree1) (ok : checkedRows fn tree l I = true) :
    Checked1 (AxisSpec10 d f a odd long (centre (slot s t rev)) A C D E
      (fun z => g z (way rev odd))) l I tree := by
  induction tree generalizing l I with
  | nil => exact .none ..
  | node r x y lo hi =>
    rw [checkedRows,Bool.and_eq_true,Bool.and_eq_true] at ok
    exact .entry (fromTicket whereAt common (valid _ _ _ ok.1.1) edge un) (lo ok.1.2) (hi ok.2)
end
end T31.Node.Record
