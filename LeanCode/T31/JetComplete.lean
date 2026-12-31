module
public import T31.JetRanges

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane.Fix
open Cert T31.Face
noncomputable section

open Set Form Block
set_option maxRecDepth 8192
variable {q : B4.Pack} {n i j l h v z m r : ℕ} {a : ℕ → ℕ} {s : ℝ} {f : Cert.Face} {x : B4.Extra}

structure Projected (d : Data) (t : Tables) (m l h v z : ℕ) : Prop where
  region : Region d t l h
  fixed : ∀ s ∈ Icc (meshVal t l) (meshVal t h), Fixed (fees d m s) s z
  smooth : ∀ k, l/128≤ k → k≤(h-1)/128 → ∀ s, InStrip t d l h k s →
    Caps d m k (atN v 768 0) s
  lines : Lines6 z (atN v 768 0)

structure Running (q : B4.Pack) (n : ℕ) (f : Cert.Face) (x : B4.Extra) (a : ℕ → ℕ) : Prop where
  ht : topology q.r.d = true
  hk : knots q.r.d = true
  sn : Sensor q.r.d q.r.t a
  hn : n<58
  st : B4.start q = true
  pt : B4.part q n f x = true

theorem Running.project (u : Running q n f x a) (hi : i<3)
    (test : StripTest q.r.d q.r.t f.ep (dir q.r.d n i) i l h v z) :
    Projected q.r.d q.r.t (dir q.r.d n i) l h v z := by
  have g := test.region u.sn u.hk
  refine ⟨g,?_,fun _ b c _ s => test.caps u.ht u.sn u.hn hi u.st u.pt b c s.2,test.six⟩
  intro s b
  obtain ⟨k,c,d,t⟩ := g.locate u.hk b
  exact test.fixed_at u.sn u.hk c d t (test.caps u.ht u.sn u.hn hi u.st u.pt c d t.2)

theorem lowkey24 (x i : ℕ) (p : i<2) : atN (atN x 24 0) 12 i = atN x 12 i := by
  have h := get_sub 12 x 2 0 i p
  rw [mul_zero,zero_add] at h
  exact h

theorem Running.obtain_row {b c e : Row} {w : Slots} (u : Running q n f x a) (hi : i<3)
    (g : PartAt b c e f.cp f.ep i r w) :
    ∃ v z, Projected q.r.d q.r.t (dir q.r.d n i) (atN (Slice b r 0) 12 0)
     (atN (Slice b r 0) 12 1) v z ∧ w = tab b c e v z r := by
  obtain ⟨j,hj,eq,b0,rfl⟩ := g
  rw [b0,lowkey24 _ _ (by decide),lowkey24 _ _ (by decide)]
  exact ⟨_,_,u.project hi (test_strip u.pt hj eq),rfl⟩

end
end T31.One.Lane.Fix
