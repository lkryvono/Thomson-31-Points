module
public meta import Lean.Elab.Command
public meta import T31Reader
public import T31.Walk10
public meta section
set_option Elab.async false
open Lean Elab Command
namespace Node10
/-- Each box has its own record file. Use module-private kernel names. -/
elab "loadRec11 " s:str : command => do
  let a ← dataFile s
  let mut p := 0
  let name (env : Environment) (e l b : Nat) :=
    mkPrivateName env (`Node10 ++ .mkSimple s!"r{e}_{l}_{b}")
  while p < a.size do
    if p+16 > a.size then throwError "short record header"
    let j := natAt a p 4
    let l := natAt a (p+4) 4
    let b := natAt a (p+8) 4
    let n := natAt a (p+12) 4
    if p+16+n > a.size then throwError "short record word"
    let v := mkRawNatLit (natAt a (p+16) n)
    p := p+16+n
    let env ← getEnv
    let ch (c : Nat) :=
      let n := name env j (l+1) (2*b+c)
      if env.contains n then mkConst n else mkConst ``Tree1.nil
    let tree := mkApp3 (mkConst ``Tree1.node) v (ch 0) (ch 1)
    liftCoreM <| addDecl <| .defnDecl {name := name env j l b, levelParams := [], type := mkConst ``Tree1, value := tree, hints := .regular 1, safety := .safe}
end Node10
