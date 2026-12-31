module
public meta import Lean.Elab.Command
public meta import T31Reader
public import T31.GeoFinal10
public meta section
set_option Elab.async false
open Lean Elab Command
/-! Readers of the data of the universal library. They only add definitions whose values are number literals. -/
namespace Node10
/-- `seen` : the value is visible in modules that import this one -/
def put11 (n : Name) (t v : Expr) (seen := true) : CommandElabM Unit := do
  liftCoreM <| addDecl (forceExpose := seen) <| .defnDecl {name := `Node10 ++ n, levelParams := [], type := t, value := v, hints := .regular 1, safety := .safe}
def words11 (a : ByteArray) (p0 k : Nat) : CommandElabM (Array Expr × Nat) := do
  let mut p := p0
  let mut ws : Array Expr := #[]
  for _ in [0:k] do
    let n := natAt a p 4
    if p+4+n > a.size then throwError "bad data"
    ws := ws.push (mkRawNatLit (natAt a (p+4) n)); p := p+4+n
  return (ws,p)
/-- one-axis data: l I m, then 36 words of `AxG`, wm, W, dt, number of tiles, 8 words per tile -/
elab "loadAxes11 " s:str : command => do
  let a ← dataFile s
  let mut p := 0
  while p < a.size do
    let l := natAt a p 4; let i := natAt a (p+4) 4
    let (w,q) ← words11 a (p+12) 39
    let k := natAt a (q+4) (natAt a q 4)
    let (t,q') ← words11 a (q+4+natAt a q 4) (8*k)
    p := q'
    let ty := mkConst ``T31.Node.Tile10
    let mut e := mkApp (mkConst ``List.nil [0]) ty
    for j in [0:k] do
      e := mkApp3 (mkConst ``List.cons [0]) ty (mkAppN (mkConst ``T31.Node.Tile10.mk) (t.extract (8*(k-1-j)) (8*(k-j)))) e
    put11 (.mkSimple s!"ax_{l}_{i}") (mkConst ``T31.Node.Axis10)
      (mkAppN (mkConst ``T31.Node.Axis10.mk) #[mkAppN (mkConst ``T31.Node.AxG.mk) (w.extract 0 36),w[36]!,w[37]!,w[38]!,e])
/-- blocks: l x y z h, then 23 words of `Geo`, ok, dead, 12 words of `Wit10`, and if h = 1 the height word and its pen -/
elab "loadLib11 " s:str : command => do
  let a ← dataFile s
  let nat := mkConst ``Nat
  let mut p := 0
  while p < a.size do
    let l := natAt a p 4; let x := natAt a (p+4) 4; let y := natAt a (p+8) 4; let z := natAt a (p+12) 4; let h := natAt a (p+16) 4
    let (w,q) ← words11 a (p+20) (if h == 1 then 39 else 37)
    p := q
    let nm (c : String) : Name := .mkSimple s!"{c}_{l}_{x}_{y}_{z}"
    put11 (nm "bg") (mkConst ``Geo) (mkAppN (mkConst ``Geo.mk) (w.extract 0 23))
    put11 (nm "bk") nat w[23]!
    put11 (nm "bd") nat w[24]!
    put11 (nm "bw") (mkConst ``T31.Node.Wit10) (mkAppN (mkConst ``T31.Node.Wit10.mk) (w.extract 25 37)) false
    if h == 1 then
      put11 (nm "bh") nat w[37]!
      put11 (nm "bp") nat w[38]! false
end Node10
