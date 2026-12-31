module
public import T31.TwoTab
@[expose] public section
namespace T31.Two
structure TriRow where
  w : Int
  v : Int
  μ : Int
  t : Int
  k : Int
  cO0 : List Int
  cO1 : List Int
  cN : List Int

structure TriDat where
  X : Int
  H : Int
  S : Int
  T : Int
  R : Int
  m : List Int
  e : List Int
  f : List Int
  g : List Int
  rho : List Int
  z : Int
  c : Int
  w0 : Int
  w1 : Int
  b : Int
  rows : List TriRow
  cutsR : List Int
  cutsZ : List Int
  cutsQ : List Int
  cutsX : List (List Int)

/-- `1000 T` times the shift of the degree `l` at the height `a / 1000`. -/
def uI (D : TriDat) (a : Int) (l : Nat) : Int := a * D.f.getD l 0 - 1000 * D.g.getD l 0
def wI (D : TriDat) (a : Int) : Int := 1000 * D.w0 + a * D.w1

/-- `2 R S (1000 T)^2` times the contribution of a plane minus `μ / S`. -/
def oneL (D : TriDat) (a μ : Int) : List Int :=
  tab 18 fun l => if l = 0 then
      (wI D a - 1000 * μ) * (2000 * D.R * (D.T * D.T)) - 60 * uI D a 0 * (D.R * D.S * (1000 * D.T))
        - D.S * sumI (tab 18 fun l => if l = 0 then 0 else D.rho.getD l 0 * (uI D a l * uI D a l))
    else -(2000 * D.T * (D.rho.getD l 0 * (uI D a l * D.e.getD l 0)))

def twoL (D : TriDat) (a a' : Int) : List Int :=
  tab 18 fun l => if l = 0 then -((wI D a + wI D a') * (500 * D.R * (D.T * D.T)))
    else -(D.S * (D.rho.getD l 0 * (uI D a l * uI D a' l)))

/-- The negative of the series of the marked point with the constant `c`. -/
def restL (D : TriDat) (c : Int) : List Int := tab 18 fun l => if l = 0 then -c else -D.e.getD l 0

def oneOk (D : TriDat) (a μ w v : Int) (cuts : List Int) : Bool :=
  posOn D.X D.H 19 (linO (pk D.X) (oneL D a μ) leg) 1000 w cuts && last w cuts == v

def twoOk (D : TriDat) (a a' lo hi : Int) (cuts : List Int) : Bool :=
  posOn D.X D.H 19 (linO (pk D.X) (twoL D a a') leg) 1000 lo cuts && last lo cuts == hi

def nearO {α : Type} (o : Ops α) (D : TriDat) (μ k : Int) : α :=
  o.add (residO o D.S (restL D (D.b + μ - D.c))) (o.smul (4398046511104 * k) (o.of [0, 0, 1024, 0, 128, 0, 24, 0, 5]))

def nearOk (D : TriDat) (μ t k r0 : Int) (cuts : List Int) : Bool :=
  decide (0 ≤ k ∧ 10240000 * k ≤ D.c * t) && (posOn D.X D.H 37 (nearO (pk D.X) D μ k) 1000 519 cuts && last 519 cuts == r0)

def triRowOk (D : TriDat) (r : TriRow) : Bool :=
  decide (0 < r.w ∧ r.w < r.v ∧ 0 < r.t ∧ r.t^2 * (1000000-r.w^2) ≤ 100000000*r.w^2) &&
    (oneOk D r.w r.μ r.w r.v r.cO0 && (oneOk D r.v r.μ r.w r.v r.cO1 && nearOk D r.μ r.t r.k 1063 r.cN))

def rowChain : Int → List TriRow → Bool
  | a, [] => a == 925
  | a, r :: l => a == r.w && rowChain r.v l

def triCheck (D : TriDat) : Bool :=
  D.X == 2 * D.H && (decide (0 < D.S ∧ 0 < D.T ∧ 0 < D.R ∧ 0 ≤ D.c) &&
  ((D.m.length == 18 && (D.e.length == 18 && (D.f.length == 18 && (D.g.length == 18 && D.rho.length == 18)))) &&
  ((List.range 18).all (fun l => decide (0 ≤ D.rho.getD l 0) && (l == 0 || (decide (0 ≤ D.m.getD l 0) && (decide (D.S * D.R ≤ D.m.getD l 0 * D.rho.getD l 0) ||
      (D.e.getD l 0 == 0 && (D.f.getD l 0 == 0 && D.g.getD l 0 == 0)))))) &&
  ((posOn D.X D.H 37 (residO (pk D.X) D.S D.m) 1000 519 D.cutsR && last 519 D.cutsR == 2000) &&
  ((posOn D.X D.H 37 (residO (pk D.X) D.S (restL D (-D.z))) 1000 853 D.cutsZ && last 853 D.cutsZ == 2000) &&
  ((posOn D.X D.H 19 (linO (pk D.X) D.f leg) 1000 (-1000) D.cutsQ && last (-1000) D.cutsQ == 925) &&
  (isZero (sub (mul [0, 1] (lin D.f leg)) (lin D.g leg)) &&
  ((twoOk D 845 845 390 940 (D.cutsX.getD 0 []) && (twoOk D 845 925 390 940 (D.cutsX.getD 1 []) &&
    twoOk D 925 925 390 940 (D.cutsX.getD 2 []))) &&
  (decide (6 * D.b * (D.R * D.S * 1000000) + 2 * 385530839 * (D.R * (D.S * D.S)) ≤
      1000000 * ((900 * D.m.getD 0 0 - 30 * sumI D.m + 54 * D.z) * (D.R * D.S) -
        sumI (tab 18 fun l => if l = 0 then 0 else D.rho.getD l 0 * (D.e.getD l 0 * D.e.getD l 0)))) &&
  (rowChain 845 D.rows && D.rows.all (triRowOk D)))))))))))

end T31.Two
