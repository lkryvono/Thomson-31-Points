module
public import T31.Translate
@[expose] public section
noncomputable section
namespace G16.Bridge
open T31 T31.Words T31.Slip T31.Face T31.CaseGeometry T31.Assembly T31.Rims T31.Census
open Production Receipt31 Finset
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 22000
namespace Card
open Orbit
structure Code where
  i : ℕ
  l : ℕ
  p : ℕ
  j : ℕ
  k : ℕ
  q : ℕ

def Code.eq (a b : Code) :=
  Nat.beq a.i b.i && Nat.beq a.l b.l && Nat.beq a.p b.p &&
  Nat.beq a.j b.j && Nat.beq a.k b.k && Nat.beq a.q b.q

theorem Code.same {a b : Code} (h : a.eq b = true) : a = b := by
  cases a; cases b
  simp only [eq,Bool.and_eq_true,Nat.beq_eq] at h
  simp only [mk.injEq]
  exact ⟨h.1.1.1.1.1,h.1.1.1.1.2,h.1.1.1.2,h.1.1.2,h.1.2,h.2⟩

def code (c : Card) (j : ℕ) :=
  Code.mk c.mid c.l (c.prev j) (c.item j) (c.item (j+1)) (c.item (j+2))

def Code.bid (e : Code) (d : Scheme) (t : Ticket) :=
  Bid d e.i e.l e.p e.j e.k e.q t.val

structure Stamp (d : Scheme) where
  tag : Code
  t : Ticket
  proof : tag.bid d t

structure Track (d : Scheme) where
  tag : ℕ → Code
  select : ℕ → Ticket
  ok : ∀ i, (tag i).bid d (select i)

variable {d : Scheme}
def atom (x : Stamp d) : Track d :=
  ⟨fun _ => x.tag,fun _ => x.t,fun _ => x.proof⟩
def branch (m : ℕ) (u v : Track d) : Track d :=
  ⟨fun i => bif Nat.blt i m then u.tag i else v.tag i,
   fun i => bif Nat.blt i m then u.select i else v.select i,by
     intro i;cases Nat.blt i m;exact v.ok i;exact u.ok i⟩

structure Program (d : Scheme) where
  select : ℕ → ℕ → Ticket
  test : Card → Bool
  ok : ∀ c, test c = true → ∀ a i, i<c.n → (c.code i).bid d (select a i)
def arm (x : Track d) : Program d :=
  ⟨fun _ => x.select, fun c => T31.Lanes.every (fun i => (c.code i).eq (x.tag i)) c.n, by
    intro c b a i h
    have e := Code.same (Lanes.all_true b i h)
    rw [e];exact x.ok i⟩
def node (m : ℕ) (u v : Program d) : Program d :=
  ⟨fun z i => bif Nat.blt z m then u.select z i else v.select z i,
    fun c => u.test c && v.test c,by
      intro c b a i h
      rw [Bool.and_eq_true] at b
      cases Nat.blt a m
      · exact v.ok c b.2 a i h
      · exact u.ok c b.1 a i h⟩

def attest (x : Orbit.Wheel) (name : ℕ) (c : Card) (k : ℕ) (g : Program d) :=
  c.check d.h x && c.checkName (_root_.Speed.field name 48 0) k false &&
  c.checkName (_root_.Speed.field name 48 1) (c.n-1-k) true && g.test c

theorem exactFit (x : Orbit.Wheel) (name : ℕ) (c : Card) (k : ℕ) (g : Program d)
    (e : g.select=x.offer) (ok : attest x name c k g=true) : Fits d x name := by
  simp only [attest,Bool.and_eq_true] at ok
  have v : Explains c d x := by
    refine ⟨ok.1.1.1,fun a t ht => ?_⟩
    rw [←e]
    exact g.ok _ ok.2 a t ht
  exact ⟨⟨c,v,_,_,ok.1.1.2⟩,⟨c,v,_,_,ok.1.2⟩⟩

variable {p : Pool} {x y : Group} {l u : ℕ}
theorem atSeat (p : Pool) (j : ℕ) {v : Orbit.Wheel} (h : Fits d v (p.get j)) :
    Seating d p (fun _ => v) j (j+1) := by
  intro i l u
  rw [show i=j by omega];exact h
theorem merge (m : ℕ) (a : Seating d p x l m) (b : Seating d p y m u) :
    Seating d p (Orbit.join m x y) l u := by
  intro i s t
  unfold Orbit.join
  cases h : Nat.blt i m
  · have g : m ≤ i := by
      by_cases z : i<m
      · have := Nat.blt_eq.mpr z
        simp [h] at this
      · omega
    exact b _ g t
  · exact a _ s (Nat.blt_eq.mp h)
end Card
end G16.Bridge
end
