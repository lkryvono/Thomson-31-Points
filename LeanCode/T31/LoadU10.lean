module
public meta import Lean.Elab.Command
public meta import T31Reader
public import T31.Rec10
public meta section
set_option Elab.async false
open Lean Elab Command
namespace Node10
/-- Data of the universal tables; block (l, I) becomes the constant Node10.a{l}_{I} : TreeU -/
elab "loadUni10 " s:str : command => do
  let a ← dataFile s
  let mut p := 0
  let nm (l i : Nat) : Name := `Node10 ++ .mkSimple s!"a{l}_{i}"
  let rd (p : Nat) : Expr × Nat := let n := natAt a p 4; (mkRawNatLit (natAt a (p+4) n), p+4+n)
  let pc := mkConst ``Piece10
  while p < a.size do
    let l := natAt a p 4; let i := natAt a (p+4) 4; let n := natAt a (p+8) 4
    let (y,q) := rd (p+12); p := q
    let mut ps : Array Expr := #[]
    for _ in [0:n] do
      let k := mkRawNatLit (natAt a p 4)
      let (h,q) := rd (p+4); p := q
      let mut u : Array Expr := #[]
      for _ in [0:35] do
        let (w,q) := rd p; p := q; u := u.push w
      ps := ps.push (mkApp3 (mkConst ``Piece10.mk) k h (mkAppN (mkConst ``Uni.mk) u))
    let env ← getEnv
    let ch (c : Nat) := if env.contains (nm (l+1) (2*i+c)) then mkConst (nm (l+1) (2*i+c)) else mkConst ``TreeU.nil
    let lst := ps.foldr (fun x t => mkApp3 (mkConst ``List.cons [0]) pc x t) (mkApp (mkConst ``List.nil [0]) pc)
    liftCoreM <| addDecl <| .defnDecl {name := nm l i, levelParams := [], type := mkConst ``TreeU, value := mkApp4 (mkConst ``TreeU.node) y lst (ch 0) (ch 1), hints := .regular 1, safety := .safe}
end Node10
