module
public import T31.Consume13
public import T31.SharpSound
public import T31.Certificates.Lookup.Lookup13
public import T31.PaneLink

@[expose] public section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
open T31 T31.Words T31.Sorted
namespace G16.Box
noncomputable section
def Spot.real (a : Spot) : Corner := ⟨a.a,a.b,a.c,a.p.f,a.p.x,a.p.y,a.p.z⟩
theorem Spot.permuted (s : Spot) (j : ℕ) : (s.perm j).real = s.real.perm j := by
  simp only [Spot.perm,Corner.perm,Spot.turn,Corner.turn]
  cases Nat.blt j 3
  · cases Nat.beq (j-3) 0 <;> cases Nat.beq (j-3) 1 <;> rfl
  · cases Nat.beq j 0 <;> cases Nat.beq j 1 <;> rfl
theorem Tile.holds {t : Tile} {g : Grid} (u : t.Valid g) {i : ℕ} (e : i<t.size) :
    (t.get i).real.holds g.N g.W := by
  obtain ⟨w,h,b⟩ := u
  rcases b with b|b
  · intro _ _ _ _ _ _ _ _ _ hx hy hz hw
    exact T31.Sorted.readSharp (t.roof g w) h b e hx hy hz hw
  rw [Core.Roof.prepared_eq] at h
  rw [Core.Roof.chunk_eq] at b
  have x := T31.Lanes.all_true b i e
  rw [zero_add] at x
  intro _ _ _ _ _ _ _ _ _ hx hy hz hw
  exact (t.roof g w).concrete.read h x hx hy hz hw
end
end G16.Box
namespace G16.Pane
open G16.Box G16.Gate
noncomputable section
theorem Frame.site {s : Store} {n b : ℕ} {a : Frame} (q : ℕ)
    (test : a.test s n b q = true) (h : a.loc q ≠ 4294967295) :
    ∃ k<b, ∃ i<(s k).size, ∃ r, (a.get n q).real = ((s k).get i).real.perm r := by
  have val (x : ℕ) (f : ℕ → Bool) : Core.Roof.value x f = f x := by cases x <;> rfl
  simp only [Frame.test,val,Bool.or_eq_true,Nat.beq_eq] at test
  have u := test.resolve_left h
  generalize he : s (a.loc q /10368) = t at u
  cases t with
  | mk p o x y z w =>
    simp only [Bool.and_eq_true,Nat.blt_eq] at u
    refine ⟨a.loc q /10368,u.1.1,a.loc q/8%1296,?_,a.loc q%8,?_⟩
    · rw [he]; exact u.1.2
    rw [he,← Spot.permuted]
    exact Corner.agree_of _ u.2

theorem Frame.holds {s : Store} {b : ℕ} {a : Frame} {g : Box.Grid}
    (t : Good g s 0 b) (test : a.scan s g.n b 0 972 = true)
    {q : ℕ} (e : q<972) (active : a.loc q ≠ 4294967295) :
    (a.get g.n q).real.holds g.N g.W := by
  rw [scan,G16.every_eq] at test
  have u := T31.Lanes.all_true test q e
  rw [zero_add] at u
  obtain ⟨k,c,i,d,r,x⟩ := site q u active
  rw [x]
  intro _ _ _ _ _ _ _ _ _ hx hy hz hw
  exact Corner.posed _ (Tile.holds (t k (Nat.zero_le k) c) d) r hx hy hz hw

def Frame.sample (a : Frame) (g : Sheet) (w : Inputs) (t : Transfer) (i k m n q : ℕ) : Sample :=
  let v := a.get g.grid.n q
  let d := ((a.spec (g.colour i)).page (a.geo g) (a.line g w i)).concrete
  ⟨t.apply d,q,v.a,v.b,v.c,k,m,n⟩

theorem Frame.use {s : Store} {b : ℕ} {a : Frame} {g : Sheet}
    (t : Good g.grid s 0 b) (test : a.scan s g.grid.n b 0 972 = true)
    (paid : a.Paid g) :
    ∃ w, ∀ i<g.length, ∀ f : Transfer,
      f.gate (((a.spec (g.colour i)).page (a.geo g) (a.line g w i)).concrete) = true →
      ∀ k<(g.colour i).n, ∀ m<(g.colour i).m, ∀ n<(g.colour i).r,
      ∀ q<972, a.loc q ≠ 4294967295 →
        Ready (a.sample g w f i k m n q) (f.atLine k q) = true ∧ Linked (a.sample g w f i k m n q) := by
  obtain ⟨w,h⟩ := paid
  rw [check,G16.every_eq] at h
  refine ⟨w,?_⟩
  intro i hi f fee k hk m hm n hn q hq active
  have ok := T31.Lanes.all_true h i hi
  simp only [Bool.and_eq_true,G16.ready_eq] at ok
  let d := ((a.spec (g.colour i)).page (a.geo g) (a.line g w i)).concrete
  have y : (f.apply d).passes = true := Transfer.raw ok.2
  have u := f.key (p:=d) ok.1 fee (k:=k) (q:=q) hk hq
  constructor
  · simp only [Ready,Bool.and_eq_true,Nat.blt_eq]
    exact ⟨⟨⟨y,hq⟩,u⟩,⟨hk,hm⟩,hn⟩
  · exact holds t test hq active
end
end G16.Pane

-- The local theorem audit includes private lemmas.
