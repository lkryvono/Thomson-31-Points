module
public import T31.NodeRead10
@[expose] public section
namespace T31.Node.Record
open T31.One Lane Lane.Form Cert Node10 T31.Face Est Lane.Fix
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option exponentiation.threshold 620

def scalar (r i : ℕ) : Base := ⟨val r 0 i,val r 1 i,val r 2 i,val r 3 i,
    val r 4 i,val r 5 i,val r 6 i,val r 7 i⟩
def packed (r : ℕ) : Base := ⟨s9 (fld r 0),s9 (fld r 1),s9 (fld r 2),s9 (fld r 3),
    s9 (fld r 4),s9 (fld r 5),s9 (fld r 6),s9 (fld r 7)⟩

variable {d : Data} {r n k l I i j hh tl s t : ℕ} {u : Uni} {us : ℕ → Uni}
    {y : ℕ → Fin 24 → ℕ} {z : ℕ → ℝ} {ts rows pay : ℕ → ℕ} {lib : Tables}
    {x : ℝ} {live rev odd : Bool}

theorem packed_valid (h : ∀ a, a<8 → Fits 63 9 (val r a)) : BaseCode (packed r) (scalar r) := by
  have B (m : ℕ) (u : m<8) : Strided10 (s9 (fld r m)) (val r m) 64 := by
    have q := s9_ok (fld10 r m) (h m u)
    exact ⟨q.1,q.2⟩
  exact ⟨B 0 (by decide),B 1 (by decide),B 2 (by decide),B 3 (by decide),
    B 4 (by decide),B 5 (by decide),B 6 (by decide),B 7 (by decide)⟩

def dirNo (n : ℕ) (rev : Bool) := if rev then 2*n+1 else 2*n
def slot (s t : ℕ) (rev : Bool) := if rev then t else s
def origin (d : Data) (l I : ℕ) := (at9 d l I 0)^2

structure Common (d : Data) (n s t : ℕ) (lib : Tables) (pay rows : ℕ → ℕ) : Prop where
  sn : Sensor d lib pay
  kn : knots d = true
  top : topology d = true
  audit : every (B4.audit d lib rows) 87 = true
  bd : n<87
  left : s<65536
  right : t<65536
  guard : ∀ k, k<d.k → guardAt d n k = true

structure Samples (d : Data) (k l I i hh : ℕ) (u : Uni) (us : ℕ → Uni)
    (y : ℕ → Fin 24 → ℕ) (z : ℕ → ℝ) : Prop where
  data : UniCode u us
  lo : hh.testBit (576*i+575)=true ∧ Samples10 d k (us i) (y i) (origin d l I) (axis d l I i).lo (z i)
  hi : hh.testBit (576*(i+1)+575)=true ∧ Samples10 d k (us (i+1)) (y (i+1)) (origin d l I)
    (axis d l I i).hi (z (i+1))
  left : Detail (us i) (1-z i) (z i) (axis d l I i).lo
  right : Detail (us (i+1)) (1-z (i+1)) (z (i+1)) (axis d l I i).hi

def compare (d : Data) (n s t k l r : ℕ) (rows : ℕ → ℕ) (u : Uni) (tl hh : ℕ) : Bool :=
  if linked d n then Node10.side1 u tl hh (readK d n k) (readP d n s t)
    (atN (rows (2*n)) 768 k) (atN (rows (2*n+1)) 768 k) (eWord d k l) (packed r)
  else Node10.side1A u tl hh (readK d n k) (readP d n s t)
    (atN (rows (2*n)) 768 k) (eWord d k l) (packed r)

def CellPaid (d : Data) (n s t l I r i : ℕ) :=
  ∀ (rev : Bool) (x : ℝ), (axis d l I i).inside x →
    ((lanes10 (linked d n) rev (scalar r)).part (centre (slot s t rev)) (origin d l I)).Valid
      (fees d (dirNo n rev) x) i ((axis d l I i).frac x) x

theorem paid (a : Common d n s t lib pay rows) (sp : SpanOK d k l) (sj : j<2^l)
    (eq : 8*I+i=k*2^l+j) (lt : i<8)
    (base : BaseCode (packed r) (scalar r)) (q : Samples d k l I i hh u us y z)
    (tail : Strided10 tl (fun i => tailWord d n (y i)) 144)
    (ok : compare d n s t k l r rows u tl hh = true) :
    CellPaid d n s t l I r i := by
  have h := sp.start
  have guard := coeff_ok (a.guard k (by omega)) (a.guard (k+1) (by omega))
  intro rev x hx
  unfold compare at ok
  cases link : linked d n
  · rw [link,if_neg (by decide)] at ok
    have p := axisBound10A (y:=y) (z:=z) a.sn a.kn a.top a.audit a.bd sp sj eq lt
      (inputsA sp a.left a.right q.data base tail) ok link guard (shifts ..) (weights ..)
      ⟨q.lo.1,q.lo.2,rfl⟩ ⟨q.hi.1,q.hi.2,rfl⟩ hx
    cases rev
    · exact p.1
    exact p.2
  · rw [link,if_pos rfl] at ok
    have p := axisBound10 (y:=y) (z:=z) a.sn a.kn a.top a.audit a.bd sp sj eq lt
      (inputs sp a.left a.right q.data base tail) ok link guard (shifts ..) (weights ..)
      ⟨q.lo.1,q.lo.2,q.left,rfl⟩ ⟨q.hi.1,q.hi.2,q.right,rfl⟩ hx
    cases rev
    · exact p.1
    exact p.2

end
end T31.Node.Record
