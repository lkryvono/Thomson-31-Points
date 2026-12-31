module
public import T31.Pilot.Surface

/-!
# The numbers of the classes

`ledger` is the list of the numbers of the 71 classes. `decode` computes from such a number how many
vertices of each degree the hull has, and `exactIDs` says that these are the classes that the energy bounds
leave.
-/

@[expose] public section
noncomputable section
namespace T31.Solve
open CaseGeometry Assembly Search Search.Surface Search.Packed Search.Packed.Pilot
set_option Elab.async false
set_option maxHeartbeats 580000
set_option maxRecDepth 8192
open scoped Classical

def ledger : List ℕ := [0, 1, 2, 3, 4, 5, 6, 32, 33, 34, 35, 36, 37, 38, 64, 65, 66, 67, 68, 69, 70, 96, 97, 98, 99, 100, 101, 102, 128, 129, 130, 131, 132, 133, 160, 161, 162, 163, 164, 165, 192, 193, 194, 195, 196, 224, 225, 1024, 1025, 1026, 1027, 1028, 1029, 1030, 1056, 1057, 1058, 1059, 1060, 1061, 1088, 1089, 1090, 1091, 1092, 1093, 1120, 1121, 1122, 1123, 1124]
theorem exactIDs : Census.live=ledger := by decide +kernel

def decode (i : ℕ) : Tables31 :=
  let a := i%32
  let b := i/32%32
  let e := i/1024
  ⟨a,12+b+2*e-2*a,19+a-2*b-3*e,b,e⟩

variable {Y : Config} {A : Faceted Y}
private theorem tally (u v : Label → ℕ) (same : ∀ i, u i=v i)
    (low : ∀ i, 4 ≤ v i) (q : ℕ) :
    (Finset.univ.filter (fun i => u i=q+4)).card = Redis.mult (fun i => v i-4) q := by
  rw [funext same]
  have f (i : Label) : Redis.one q (v i-4) =
      if v i=q+4 then 1 else 0 := by
    have := low i
    unfold Redis.one
    split_ifs <;> omega
  unfold Redis.mult
  simp_rw [f]
  simp

theorem degreeCount (a : Actual A) (q : ℕ) :
    Surface.count A.atlas (q+4) = Census.n A q :=
  tally (fun i => (A.atlas.nbr i).card) (deg A)
    (fun i => congrArg Finset.card (A.nbr_eq i)) a.ready.four q

theorem atIndex (a : Actual A) : classOf A.atlas = decode (Census.index A) := by
  obtain ⟨_,u,v⟩ := Census.complete a.ready a.max a.eight
  have total := (Census.counts a.ready a.max).1
  have lo : Census.n A 0 < 32 := by omega
  have hi : Census.n A 3 < 32 := by omega
  have idx : Census.index A = Census.n A 0+32*(Census.n A 3+32*Census.n A 4) := by
    unfold Census.index Census.code
    omega
  have f0 : Census.index A%32=Census.n A 0 := by
    rw [idx,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lo]
  have cut : Census.index A/32=Census.n A 3+32*Census.n A 4 := by
    rw [idx,Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt lo,Nat.zero_add]
  have f3 : Census.index A/32%32=Census.n A 3 := by
    rw [cut,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi]
  have f4 : Census.index A/1024=Census.n A 4 := by
    rw [show (1024:ℕ)=32*32 by rfl,←Nat.div_div_eq_div_mul,cut,
        Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt hi,Nat.zero_add]
  have f1 : 12+Census.n A 3+2*Census.n A 4-2*Census.n A 0=Census.n A 1 := by omega
  have f2 : 19+Census.n A 0-2*Census.n A 3-3*Census.n A 4=Census.n A 2 := by omega
  unfold decode classOf
  have h (i : ℕ) := degreeCount a i
  have t0 : Surface.count A.atlas 4 = Census.n A 0 := h 0
  have t1 : Surface.count A.atlas 5 = Census.n A 1 := h 1
  have t2 : Surface.count A.atlas 6 = Census.n A 2 := h 2
  have t3 : Surface.count A.atlas 7 = Census.n A 3 := h 3
  have t4 : Surface.count A.atlas 8 = Census.n A 4 := h 4
  simp only [f0,f3,f4,f1,f2,t0,t1,t2,t3,t4]

def Done (s : Plan) (i : ℕ) :=
  ∀ {Y : Config} (A : Faceted Y), Actual A → classOf A.atlas=decode i → Run.Here A s

theorem attachClass {s : Plan} {i : ℕ} {t : Tables31} {codes : List ℕ}
    {book : Request → Prop} {initial : P.Entry → Prop}
    (atID : decode i=t)
    (complete : ∀ {Y : Config} (A : Faceted Y), Actual A → classOf A.atlas=t →
      StarPrice A t book initial → FacePrice A t book → Run.Here A (plan codes))
    (p13 : ∀ {Y : Config} (A : Faceted Y), Actual A → classOf A.atlas=t → StarPrice A t book initial)
    (p16 : ∀ {Y : Config} (A : Faceted Y), Actual A → classOf A.atlas=t → FacePrice A t book)
    (included : ∀ k∈codes, k∈s.terminals) : Done s i := by
  intro Y A a h
  have ht := h.trans atID
  obtain ⟨k,σ,m,v⟩ := complete A a ht (p13 A a ht) (p16 A a ht)
  exact ⟨k,σ,included k m,v⟩

theorem branches {s : Plan} (all : ∀ i∈ledger, Done s i) : Branches s (fun _ => plan []) := by
  intro Y A a live _ _ _
  rw [exactIDs] at live
  exact all _ live A a (atIndex a)
end T31.Solve
end
