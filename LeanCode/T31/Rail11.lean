module
public import T31.Certificates.Rows.Rows11
public import T31.NodePlan10
@[expose] public section
noncomputable section
namespace T31.Node.Red
open T31.One Lane Lane.Fix Cert T31.Face Est Record Node10
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
structure Rail where
  (n s t : ℕ)
  tree : ℕ → Tree1
  extent : Span9
structure Edge where
  r : Rail
  rev : Bool
  delta : ℕ
def Edge.shift (e : Edge) := slot e.r.s e.r.t e.rev
structure Ledger (d : Data) (lib : Tables) (pay rows : ℕ → ℕ) (u : ℕ → TreeU) : Prop where
  sn : Sensor d lib pay
  kn : knots d = true
  top : topology d = true
  audit : every (B4.audit d lib rows) 87 = true
  books : ∀ i, i<3 → book d (u i) 0 i = true
def railCheck (d : Data) (rows : ℕ → ℕ) (u : ℕ → TreeU) (r : Rail) :=
  Nat.blt r.n 87 && Nat.blt r.s 65536 && Nat.blt r.t 65536 && every (guardAt d r.n) d.k &&
  every (fun i => scan d r.n r.s r.t rows (u i) (r.tree i) 0) 3
structure Paid (d : Data) (rows : ℕ → ℕ) (r : Rail) : Prop where
  base : ∃ lib pay, Common d r.n r.s r.t lib pay rows
  scan : ∀ i, i < 3 → Tickets d r.n r.s r.t rows 0 i (r.tree i)
variable {d : Data} {lib : Tables} {rows pay : ℕ → ℕ} {u : ℕ → TreeU} {r : Rail}
theorem rail_ok (L : Ledger d lib pay rows u) (h : railCheck d rows u r = true) :
    Paid d rows r := by
  simp only [railCheck,Bool.and_eq_true,Nat.blt_eq] at h
  obtain ⟨⟨⟨⟨n,s⟩,t⟩,g⟩,checks⟩ := h
  exact ⟨⟨lib,pay,L.sn,L.kn,L.top,L.audit,n,s,t,each g⟩,
    fun i hi => scan_ok (L.books _ hi) (each checks i hi)⟩
def edgeOK (d : Data) (f a : ℕ) (long : Bool) (x : Edge) :=
  Nat.beq (dir d f a) (dirNo x.r.n x.rev) && (long || !linked d x.r.n) &&
  fits9 x.r.extent d f a
structure Placed (d : Data) (rows : ℕ → ℕ) (f a : ℕ) (long : Bool) (x : Edge) : Prop where
  paid : Paid d rows x.r
  dr : dir d f a = dirNo x.r.n x.rev
  un : long = false → linked d x.r.n = false
  fits : fits9 x.r.extent d f a = true
variable {f a b c i j k hm goal : ℕ} {odd long : Bool} {x y z : Edge}
theorem place (h : Paid d rows x.r) (q : edgeOK d f a long x = true) :
    Placed d rows f a long x := by
  simp only [edgeOK,Bool.and_eq_true,Nat.beq_eq,Bool.or_eq_true,Bool.not_eq_true'] at q
  exact ⟨h,q.1.1,fun v => q.1.2.resolve_left (by simp [v]),q.2⟩
theorem Placed.axis {A C D E : ℕ} {g : ℕ → Way → Side} (p : Placed d rows f a long x)
    (w : Position A C D E g) (i : ℕ) (b : i<3) (odd : Bool) :
    Checked1 (AxisSpec10 d f a odd long (centre x.shift) A C D E
      (fun z => g z (way x.rev odd))) 0 i (x.r.tree i) := by
  obtain ⟨_,_,com⟩ := p.paid.base
  exact liftRows w com p.dr p.un (p.paid.scan _ b)
def fc (hm goal : ℕ) (x y z : Edge) : Node10.Face := ⟨hm,x.delta,y.delta,z.delta,goal⟩
def trial (d : Data) (geo : ℕ → ℕ → ℕ → Tree3) (f hm goal : ℕ) (long : Bool) (tgt : ℤ)
    (a b c i j k : ℕ) (odd : Bool) (x y z : Edge) :=
  let v := fc hm goal x y z
  let m := roots x.r.extent y.r.extent z.r.extent i j k
  Nat.beq m 0 || (planBool d f a b c v x.shift y.shift z.shift tgt &&
    Node10.walk long v (way x.rev odd) (way y.rev odd) (way z.rev odd)
      (geo i j k) (x.r.tree i) (y.r.tree j) (z.r.tree k) m)
variable {geo : ℕ → ℕ → ℕ → Tree3} {tgt : ℤ}
theorem trial_ok (G : Universal11 d geo) (X : Placed d rows f a long x)
    (Y : Placed d rows f b long y) (Z : Placed d rows f c long z)
    (ij : i≤j) (jk : j≤k) (bd : k<3)
    (h : trial d geo f hm goal long tgt a b c i j k odd x y z = true) :
    Root10 d (price10 d f a b c odd) (tgt/scale) x.r.extent y.r.extent z.r.extent i j k := by
  simp only [trial,Bool.or_eq_true,Bool.and_eq_true] at h
  rcases h with q|⟨p,w⟩
  · exact empty_root10 q
  exact run_root10 (plan10_ok p odd long (way x.rev odd) (way y.rev odd) (way z.rev odd))
    (G i j k ij jk bd) (X.axis pos0 i (by omega) odd) (Y.axis pos1 j (by omega) odd)
    (Z.axis pos2 k bd odd) (Nat.beq_refl _) w
end T31.Node.Red
end
