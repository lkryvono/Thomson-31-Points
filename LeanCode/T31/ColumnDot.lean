module
public import T31.ColumnAng

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane
open Cert Finset
noncomputable section

def highTags (n x : ℕ) := (rep 168 n &&& (x >>> 36))*totalTag
def plusCost (x : ℕ) (d : Data) (i : ℕ) (g : PGrid) :=
   ((x >>> 104) &&& bits (rep 168 g.n) 64)*unit + angWord d i g
def guard117 (n : ℕ) := rep 168 n <<< 117
def comp117 (n x m : ℕ) :=
  guard117 n &&& (guard117 n+x-m) = guard117 n
def subCost (n x t : ℕ) :=
  (bits (rep 168 n &&& (x >>> 36)) 168 &&& t) - highTags n x +
   (rep 168 n &&& (x >>> 36))*((off-3*ctr)*unit)
def hdrTest (g : PGrid) (x : ℕ) := (x &&& bits (rep 168 g.n) 104) =
  bits (rep 168 g.n &&& (x >>> 36)) 168 &&& g.keys
def cardTest (n x t : ℕ) :=
  (bits (rep 168 n &&& (x >>> 36)) 168 &&& t) &&& (bits (rep 168 n) 48 <<< 120) = highTags n x

theorem primitive_dot {g : PGrid} {p : TP} {t i : ℕ} {d : Data} (o : g.o = rep 168 g.n)
    (ok : dotAll d i p g t = true) :
    hdrTest g p.values ∧ cardTest g.n p.values t ∧
    comp117 g.n (plusCost p.values d i g) (subCost g.n p.values t) := by
  unfold dotAll at ok
  rw [show bindN = (fun x f => f x) from funext (fun x => funext (bind_eq x))] at ok
  obtain ⟨k,z⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp k
  unfold hdrTest cardTest comp117 plusCost subCost highTags guard117
  rw [← o]
  refine ⟨Nat.eq_of_beq_eq_true u,Nat.eq_of_beq_eq_true v,?_⟩
  rw [← add_assoc]
  exact Nat.eq_of_beq_eq_true z

theorem unpack117 {f m : ℕ → ℕ} {n : ℕ} (a : Fits 117 n f) (b : Fits 117 n m)
    (ok : comp117 n (pack 168 n f) (pack 168 n m)) {r : ℕ} (hr : r<n) : m r ≤ f r := by
  unfold comp117 guard117 at ok
  rw [Nat.shiftLeft_eq,rep_mul (by decide : 0<168),add_comm] at ok
  exact packed_valid (by decide : 117<168) f m a b ok hr

theorem dot_paid {g : QBGrid} {v : VP} {x i : ℕ} {d : Data} (a : GeoColumns g) (b : RowsOK v)
    (h : Hits g v x) (ok : comp117 g.g.n (plusCost x d i g.g)
       (subCost g.g.n x (pack 168 g.g.n (rowSum g v)))) {r : ℕ} (hr : r<g.g.n) (k : onN x r = true) :
    dueN g v r ≤ raised x d i g.g r := by
  unfold plusCost subCost highTags at ok
  rw [take_price,ang_pack d i a,pack_mul,pack_add,filter_pack (fit_sum a b),due_pack h] at ok
  have z := unpack117 (raised_fit x d i a) (due_fit (x:=x) a b) ok hr
  rw [filtered,if_pos k] at z
  exact z

structure PriceDot (g : QBGrid) (v : VP) (x : ℕ) (d : Data) (i r : ℕ) : Prop where
  range : r<g.g.n
  geom : laneKey x r = read168 g.g.keys r
  rows : RowsOK v
  unique0 : (nodesOn g v r 0).card = 1
  unique1 : (nodesOn g v r 1).card = 1
  unique2 : (nodesOn g v r 2).card = 1
  paid : dueN g v r ≤ raised x d i g.g r

theorem dot_ok {g : QBGrid} {p : TP} {v : VP} {h k r i : ℕ} {d : Data}
    (a : GeoColumns g) (b : RowsOK v) (t : Tight 168 g.g.n p.values)
    (ok : dotAll d i p g.g (sigma (fun j => multiTerm g (atN v.nc 352 j)) v.nn) = true)
    (q : atN (get 168 p.values r) 40 0 = selectKey h k) : PriceDot g v p.values d i r := by
  rw [sigma_pack a b] at ok
  obtain ⟨c,m,u⟩ := primitive_dot a.ones ok
  unfold cardTest at m
  rw [filter_pack (fit_sum a b)] at m
  have hits : Hits g v p.values := fun _ j t => match_counts a b m j t
  obtain ⟨j,l⟩ := on_key t q
  obtain ⟨n0,n1,n2⟩ := hits r j l
  exact ⟨j,geo_head a.keys c j l,b,n0,n1,n2,dot_paid a b hits u j l⟩

end
end T31.One.Lane
