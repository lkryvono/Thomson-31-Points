module

public meta import Lean.Elab.Command
public meta import Lean.Elab.Tactic.Basic

/-!
# The reader of the certificates

The certificates are large natural numbers. They are stored as binary files, little endian, next to the
Lean modules that use them. The commands of this file read such a file while the module is elaborated and
add its numbers to the environment as definitions whose values are `Nat` literals. Some commands add
structures, functions or equalities that are built from these literals.

Nothing in this file is part of the trusted base. A command can only propose declarations; the kernel
type-checks every declaration, and every statement about the numbers is a theorem that the kernel
checks. The numbers can be inspected with `#print`.

Lake compiles this file to native code (`precompileModules`). A command reads a file only from the folder
of the module that contains the command.
-/

public meta section

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

open Lean Elab Command

/-- The number whose digits to the base 256 are the `n` bytes of `a` from position `i` on, the least
significant byte first. -/
partial def natAt (a : ByteArray) (i n : Nat) : Nat := Id.run do
  if n > 128 then
    let m := n / 2
    return (natAt a i m) ||| ((natAt a (i+m) (n-m)) <<< (8*m))
  let mut v := 0
  let mut buf : UInt64 := 0
  for k in [0:n] do
    buf := (buf <<< 8) ||| a[i+n-k-1]!.toUInt64
    if k % 7 == 6 then
      v := (v <<< 56) ||| buf.toNat
      buf := 0
  return (v <<< (8*(n%7))) ||| buf.toNat

/-- The contents of a data file. The file lies in the folder of the present Lean module. -/
def dataFile (s : TSyntax `str) : CommandElabM ByteArray := do
  let name := s.getString
  if name.any (fun c => c == '/' || c == '\\') then throwError "a data file lies next to its module"
  let some dir := (System.FilePath.mk (← getFileName)).parent | throwError "no folder"
  IO.FS.readBinFile (dir / name)

/-- Adds the definition `n : Nat := v` for a literal `v`. With `visible` the value can be used by the
modules that import the present one. -/
def addNumber (n : Name) (v : Nat) (visible : Bool) : CommandElabM Unit :=
  liftCoreM <| addDecl (forceExpose := visible) <| .defnDecl
    {name := n, levelParams := [], type := mkConst ``Nat, value := mkRawNatLit v, hints := .regular 1, safety := .safe}

/-- Reads a sequence of named numbers. A record consists of the length of the number (4 bytes), the length
of the name (1 byte), the name, and the number. -/
def numbersOf (a : ByteArray) (add : String → Nat → CommandElabM Unit) : CommandElabM Unit := do
  let mut p := 0
  while p < a.size do
    if p+5 > a.size then throwError "bad header"
    let n := natAt a p 4
    let l := natAt a (p+4) 1
    let some id := String.fromUTF8? (a.extract (p+5) (p+5+l)) | throwError "bad name"
    p := p+5+l
    if p+n > a.size then throwError "bad data"
    add id (natAt a p n)
    p := p+n

/-- The name of a declaration that is private to the present module. -/
def ownName (n : Name) : CommandElabM Name := return mkPrivateName (← getEnv) n

/-- Named numbers, private to the module. -/
elab "loadWords " s:str : command => do
  numbersOf (← dataFile s) fun id v => do addNumber (← ownName (.mkSimple id)) v false
@[inherit_doc commandLoadWords_] elab "feed7 " s:str : command => do
  numbersOf (← dataFile s) fun id v => do addNumber (← ownName (.mkSimple id)) v false

/-- Named numbers, private to the module, in the present namespace. -/
elab "loadJob " s:str : command => do
  let ns ← getCurrNamespace
  numbersOf (← dataFile s) fun id v => do addNumber (← ownName (ns ++ .mkSimple id)) v false

/-- Named numbers; those whose name begins with `Common16` are visible to other modules, the others are
private. -/
elab "readBook16 " s:str : command => do
  numbersOf (← dataFile s) fun id v => do
    if id.startsWith "Common16" then addNumber (.mkSimple id) v true else addNumber (← ownName (.mkSimple id)) v false
@[inherit_doc commandReadBook16_] elab "readUnit16 " s:str : command => do
  numbersOf (← dataFile s) fun id v => do
    if id.startsWith "Common16" then addNumber (.mkSimple id) v true else addNumber (← ownName (.mkSimple id)) v false

/-- Named numbers that other modules can use. -/
elab "loadTable31 " s:str : command => do numbersOf (← dataFile s) fun id v => addNumber (.mkSimple id) v true
@[inherit_doc commandLoadTable31_] elab "loadWage31 " s:str : command => do
  numbersOf (← dataFile s) fun id v => addNumber (.mkSimple id) v true

/-- Named numbers with public names. -/
elab "loadShared " s:str : command => do numbersOf (← dataFile s) fun id v => addNumber (.mkSimple id) v false

/-- The whole file is one number, called `code`, in the present namespace. -/
elab "loadCode " s:str : command => do
  let a ← dataFile s
  addNumber ((← getCurrNamespace) ++ `code) (natAt a 0 a.size) true

/-- Publishes three words of a job: the literals to which the kernel reduces `feeRows`, `priceWord` and
`ratesWord`. -/
elab "publishPrices" : command => do
  let ns ← getCurrNamespace
  for (src,id) in [("feeRows","wildPrice"),("priceWord","starPrice"),("ratesWord","wildRates")] do
    let env ← getEnv
    let name := mkPrivateName env (ns ++ .mkSimple src)
    let .ok val := Kernel.whnf env {} (mkConst name) | throwError "reading {name}"
    let .lit (.natVal v) := val | throwError "expected numeral"
    addNumber (ns ++ .mkSimple id) v true

/-! ## Circuits

The step function of the search is a circuit of operations on natural numbers, stored as a list of gates.
The following commands and tactics build this function as a term with shared subterms, together with the
equality between two forms of it. -/

def gate31 (i : Nat) : Name :=
  match i with
  | 0 => ``Nat.land | 1 => ``Nat.lor | 2 => ``Nat.xor | 3 => ``Nat.add
  | 4 => ``Nat.sub | 5 => ``Nat.mul | 6 => ``Nat.shiftLeft
  | 7 => ``Nat.shiftRight | _ => ``Nat.div
def name31 (a : ByteArray) (i : Nat) : Name × Nat :=
  let n := natAt a i 4
  (Name.mkSimple (String.fromUTF8! (a.extract (i+4) (i+4+n))), i+4+n)
elab "circuit31 " s:str : command => do
  let a ← dataFile s
  let mut p := 0
  while p < a.size do
    let (id, q) := name31 a p
    let ar := natAt a q 4
    let (rt,p₀) := name31 a (q+4)
    let mut tys := #[]
    p := p₀
    for _ in [:ar] do
      let (t,p₁) := name31 a p
      tys := tys.push (mkConst t)
      p := p₁
    let n := natAt a p 4
    let out := natAt a (p+4) 4
    let mut tab : Array Expr := Array.emptyWithCapacity n
    p := p+8
    for _ in [:n] do
      let code := a[p]!.toNat
      p := p+1
      if code < 9 then
        tab := tab.push (mkApp2 (mkConst (gate31 code)) tab[natAt a p 4]! tab[natAt a (p+4) 4]!)
        p := p+8
      else if code == 9 then
        let l := natAt a p 4
        tab := tab.push (mkRawNatLit (natAt a (p+4) l))
        p := p+4+l
      else if code == 10 then
        tab := tab.push (mkBVar (ar - 1 - natAt a p 4))
        p := p+4
      else if code == 11 then
        let (ty,r) := name31 a p
        p := r
        tab := tab.push (.proj ty (natAt a (p+4) 4) tab[natAt a p 4]!)
        p := p+8
      else
        let (f, t) := if code == 12 then (rt ++ `mk, p) else name31 a p
        let l := natAt a t 4
        p := t+4
        let mut v := mkConst f
        for _ in [:l] do
          v := mkApp v tab[natAt a p 4]!
          p := p+4
        tab := tab.push v
    let mut val := tab[out]!
    let mut ty := mkConst rt
    for i in [:ar] do
      let row := tys[ar-1-i]!
      val := mkLambda (.mkSimple s!"v{i}") .default row val
      ty := mkForall .anonymous .default row ty
    liftCoreM <| (fun d => addDecl d (forceExpose := true)) <| .defnDecl {name := id, levelParams := [], type := ty, value := val, hints := .regular 1, safety := .safe}
  if p != a.size then throwError "bad circuit length"

elab "abbrev31 " s:str : command => do
  let a ← dataFile s
  let mut p := 0
  while p < a.size do
    let (id, q) := name31 a p
    let ar := natAt a q 4
    let (rt,p₀) := name31 a (q+4)
    let mut tys := #[]
    p := p₀
    for _ in [:ar] do
      let (t,p₁) := name31 a p
      tys := tys.push (mkConst t)
      p := p₁
    let n := natAt a p 4
    let out := natAt a (p+4) 4
    let mut tab : Array Expr := Array.emptyWithCapacity n
    p := p+8
    for _ in [:n] do
      let code := a[p]!.toNat
      p := p+1
      if code < 9 then
        tab := tab.push (mkApp2 (mkConst (gate31 code)) tab[natAt a p 4]! tab[natAt a (p+4) 4]!)
        p := p+8
      else if code == 9 then
        let l := natAt a p 4
        tab := tab.push (mkRawNatLit (natAt a (p+4) l))
        p := p+4+l
      else if code == 10 then
        tab := tab.push (mkBVar (ar - 1 - natAt a p 4))
        p := p+4
      else if code == 11 then
        let (ty,r) := name31 a p
        p := r
        tab := tab.push (.proj ty (natAt a (p+4) 4) tab[natAt a p 4]!)
        p := p+8
      else
        let (f, t) := if code == 12 then (rt ++ `mk, p) else name31 a p
        let l := natAt a t 4
        p := t+4
        let mut v := mkConst f
        for _ in [:l] do
          v := mkApp v tab[natAt a p 4]!
          p := p+4
        tab := tab.push v
    let mut val := tab[out]!
    let mut ty := mkConst rt
    for i in [:ar] do
      let row := tys[ar-1-i]!
      val := mkLambda (.mkSimple s!"v{i}") .default row val
      ty := mkForall .anonymous .default row ty
    liftCoreM <| (fun d => addDecl d (forceExpose := true)) <| .defnDecl {name := id, levelParams := [], type := ty, value := val, hints := .abbrev, safety := .safe}
  if p != a.size then throwError "bad circuit length"

elab "restore " file:str src:ident lemmaName:ident : command => do
  let a ← dataFile file
  let (id, q) := name31 a 0
  let ar := natAt a q 4
  let (rt,p₀) := name31 a (q+4)
  let mut tys := #[]
  let mut p := p₀
  for _ in [:ar] do
    let (t,p₁) := name31 a p
    tys := tys.push (mkConst t)
    p := p₁
  let n := natAt a p 4
  let out := natAt a (p+4) 4
  let mut tab : Array (Expr × Expr × Expr) := #[]
  p := p+8
  let nr := fun x => mkApp2 (mkConst `Eq.refl [.succ .zero]) (mkConst `Nat) x
  for i in [:n] do
    let code := a[p]!.toNat
    p := p+1
    if code < 9 then
      let (x,u,hx) := tab[natAt a p 4]!
      let (y,v,hy) := tab[natAt a (p+4) 4]!
      let swap := a[a.size-n+i]!.toNat == 1
      let f := mkConst (gate31 code)
      let l := if swap then mkApp2 f y x else mkApp2 f x y
      let op := if swap then mkConst (.mkSimple s!"swapG{code}") else mkApp (mkConst `node31) f
      let proof := mkApp6 op x y u v hx hy
      tab := tab.push (l,mkApp2 f u v,proof)
      p := p+8
    else if code == 9 then
      let l := natAt a p 4
      let x := mkRawNatLit (natAt a (p+4) l)
      tab := tab.push (x,x,nr x)
      p := p+4+l
    else if code == 10 then
      let x := mkBVar (ar - 1 - natAt a p 4)
      tab := tab.push (x,x,x)
      p := p+4
    else if code == 11 then
      let (ty,r) := name31 a p
      p := r
      let x := Expr.proj ty (natAt a (p+4) 4) tab[natAt a p 4]!.1
      tab := tab.push (x,x,nr x)
      p := p+8
    else
      let l := natAt a p 4
      p := p+4
      let mut v := mkConst (rt ++ `mk)
      let mut pf := mkConst (.mkSimple s!"app{rt}")
      for _ in [:l] do
        let (x,u,h) := tab[natAt a p 4]!
        v := mkApp v u
        pf := mkApp3 pf x u h
        p := p+4
      tab := tab.push (v,v,pf)
  unless p+n == a.size do throwError "bad data"
  let mut val := tab[out]!.2.1
  let mut proof := tab[out]!.2.2
  let mut ty := mkConst rt
  let mut lhs := mkConst src.getId
  let mut rhs := mkConst id
  for i in [:ar] do
    lhs := mkApp lhs (mkBVar (ar-1-i))
    rhs := mkApp rhs (mkBVar (ar-1-i))
  let mut eqn := mkApp3 (mkConst `Eq [.succ .zero]) ty lhs rhs
  for i in [:ar] do
    let row := tys[ar-1-i]!
    let nm := Name.mkSimple s!"v{i}"
    val := mkLambda nm .default row val
    proof := mkLambda nm .default row proof
    ty := mkForall nm .default row ty
    eqn := mkForall nm .default row eqn
  liftCoreM <| (fun d => addDecl d (forceExpose := true)) <| .defnDecl {name := id, levelParams := [], type := ty, value := val, hints := .regular 1, safety := .safe}
  liftCoreM <| addDecl <| .thmDecl {name := lemmaName.getId, levelParams := [], type := eqn, value := proof}

elab "resumeNat " file:str src:ident lemmaName:ident : command => do
  let a ← dataFile file
  let (id, q) := name31 a 0
  let ar := natAt a q 4
  let (rt,p₀) := name31 a (q+4)
  let mut tys := #[]
  let mut p := p₀
  for _ in [:ar] do
    let (t,p₁) := name31 a p
    tys := tys.push (mkConst t)
    p := p₁
  let n := natAt a p 4
  let out := natAt a (p+4) 4
  let mut tab : Array (Expr × Expr × Expr) := #[]
  p := p+8
  let nr := fun x => mkApp2 (mkConst `Eq.refl [.succ .zero]) (mkConst `Nat) x
  for i in [:n] do
    let code := a[p]!.toNat
    p := p+1
    if code < 9 then
      let (x,u,hx) := tab[natAt a p 4]!
      let (y,v,hy) := tab[natAt a (p+4) 4]!
      let swap := a[a.size-n+i]!.toNat == 1
      let f := mkConst (gate31 code)
      let l := if swap then mkApp2 f y x else mkApp2 f x y
      let op := if swap then mkConst (.mkSimple s!"swapG{code}") else mkApp (mkConst `node31) f
      let proof := mkApp6 op x y u v hx hy
      tab := tab.push (l,mkApp2 f u v,proof)
      p := p+8
    else if code == 9 then
      let l := natAt a p 4
      let x := mkRawNatLit (natAt a (p+4) l)
      tab := tab.push (x,x,nr x)
      p := p+4+l
    else if code == 10 then
      let x := mkBVar (ar - 1 - natAt a p 4)
      tab := tab.push (x,x,x)
      p := p+4
    else if code == 11 then
      let (ty,r) := name31 a p
      p := r
      let x := Expr.proj ty (natAt a (p+4) 4) tab[natAt a p 4]!.1
      tab := tab.push (x,x,nr x)
      p := p+8
    else
      let l := natAt a p 4
      p := p+4
      let mut v := mkConst (rt ++ `mk)
      let mut pf := mkConst (.mkSimple s!"app{rt}")
      for _ in [:l] do
        let (x,u,h) := tab[natAt a p 4]!
        v := mkApp v u
        pf := mkApp3 pf x u h
        p := p+4
      tab := tab.push (v,v,pf)
  unless p+n == a.size do throwError "bad data"
  let mut val := tab[out]!.2.1
  let mut proof := tab[out]!.2.2
  let mut ty := mkConst rt
  let mut lhs := mkConst src.getId
  let mut rhs := mkConst id
  for i in [:ar] do
    lhs := mkApp lhs (mkBVar (ar-1-i))
    rhs := mkApp rhs (mkBVar (ar-1-i))
  let mut eqn := mkApp3 (mkConst `Eq [.succ .zero]) ty lhs rhs
  for i in [:ar] do
    let row := tys[ar-1-i]!
    let nm := Name.mkSimple s!"v{i}"
    val := mkLambda nm .default row val
    proof := mkLambda nm .default row proof
    ty := mkForall nm .default row ty
    eqn := mkForall nm .default row eqn
  liftCoreM <| (fun d => addDecl d (forceExpose := true)) <| .defnDecl {name := id, levelParams := [], type := ty, value := val, hints := .abbrev, safety := .safe}
  liftCoreM <| addDecl <| .thmDecl {name := lemmaName.getId, levelParams := [], type := eqn, value := proof}

open Lean Elab Tactic Meta

elab "kernel_rfl" : tactic => do
  let g ← getMainGoal
  let some (_,l,_) := (← instantiateMVars (← g.getType)).headBeta.eq? | throwError "expected equality"
  g.assign (← Meta.mkEqRefl l)
  replaceMainGoal []

def primitive31 (n : Name) : Bool := (List.range 9).any (fun i => n == gate31 i)
def see31 (e : Expr) : MetaM Expr := do
  if let some n := e.getAppFn.constName? then
    if primitive31 n then return e
  withTransparency .all <| withCanUnfoldPred (fun _ info => pure (!primitive31 info.name)) (whnf e)
partial def align31 (a b : Expr) (seen : IO.Ref (Std.HashMap (Expr × Expr) Expr)) (path : String) : MetaM Expr := do
  if let some eq := (← seen.get)[(a,b)]? then return eq
  let l ← see31 a
  let r ← see31 b
  let mut term ← mkEqRefl a
  if l != r then
    if let some n := l.getAppFn.constName? then
      if primitive31 n && r.isAppOfArity n 2 then
        let x := l.appFn!.appArg!
        let y := l.appArg!
        let u := r.appFn!.appArg!
        let v := r.appArg!
        let e ← align31 x u seen (path ++ "L")
        let f ← align31 y v seen (path ++ "R")
        term := mkApp7 (mkConst `node31) (mkConst n) x y u v e f
      else if !(← isDefEq l r) then
        throwError "at {path}, different heads {l.getAppFn} / {r.getAppFn}"
    else if !(← isDefEq l r) then
      throwError "at {path}, leaves {l.getAppFn} / {r.getAppFn}"
  seen.modify (·.insert (a,b) term)
  return term
elab "gate_match" : tactic => withMainContext do
  let g ← getMainGoal
  let some (_,l,r) := (← instantiateMVars (← g.getType)).headBeta.eq? | throwError "expected equality"
  let seen ← IO.mkRef ({} : Std.HashMap (Expr × Expr) Expr)
  let pf ← align31 l r seen ""
  g.assign pf
  replaceMainGoal []

elab "extract31" h:ident path:str : tactic => withMainContext do
  let mut pf ← getFVarFromUserName h.getId
  let some (_,l,_) := (← inferType pf).eq? | throwError "expected equality"
  let mut e := l
  for c in path.getString.toList do
    let r ← see31 e
    unless r.isAppOfArity `Nat.lor 2 do throwError "not OR at {r.getAppFn}"
    let a := r.appFn!.appArg!
    let b := r.appArg!
    pf := mkApp3 (mkConst (if c=='L' then `pullL31 else `pullR31)) a b pf
    e := if c=='L' then a else b
  let g ← getMainGoal
  g.assign pf
  replaceMainGoal []

def beta31 (e : Expr) : MetaM Expr := do
  let some f := e.getAppFn.constName? | throwError "expected constant"
  let some body := (← getConstInfo f).value? | throwError "definition needed"
  return (mkAppN body e.getAppArgs).headBeta

elab "inline_gate" : tactic => withMainContext do
  let g ← getMainGoal
  let some (_,l,r) := (← instantiateMVars (← g.getType)).eq? | throwError "expected equality"
  let m := r.appArg!
  let f := r.appFn!.appFn!
  let b := r.appFn!.appArg!
  let a ← beta31 b
  let lhs ← beta31 l
  let rhs ← beta31 (mkApp2 f a m)
  unless lhs == rhs do throwError "not structurally equal"
  let pf := mkApp7 (mkConst `inline31) f l a b m (← mkEqRefl l) (← mkEqRefl a)
  g.assign pf
  replaceMainGoal []


/-! ## Hexadecimal numerals -/

open Term

namespace CAP.Transport

/-- The value of a hexadecimal digit given by its byte, or `16` for another byte. -/
@[inline] def digit (c : UInt8) : UInt64 :=
  if 48 ≤ c && c ≤ 57 then (c - 48).toUInt64
  else if 97 ≤ c && c ≤ 102 then (c - 87).toUInt64
  else if 65 ≤ c && c ≤ 70 then (c - 55).toUInt64
  else 16

/-- The number with the digits `b[lo], …, b[hi - 1]` for `hi - lo ≤ 15`, as a machine word; the
second component is `false` if a byte is not a hexadecimal digit. -/
def word (b : ByteArray) (lo hi : Nat) : UInt64 × Bool := Id.run do
  let mut v : UInt64 := 0
  let mut ok := true
  for i in [lo:hi] do
    let d := digit (b.get! i)
    if d == 16 then ok := false
    v := (v <<< 4) ||| d
  return (v, ok)

/-- The number whose hexadecimal digits are the bytes `b[lo], …, b[hi - 1]`, most significant
digit first; `none` if a byte is not a hexadecimal digit. -/
partial def hexValue (b : ByteArray) (lo hi : Nat) : Option Nat :=
  if hi - lo ≤ 15 then
    let (v, ok) := word b lo hi
    if ok then some v.toNat else none
  else
    let mid := (lo + hi) / 2
    match hexValue b lo mid, hexValue b mid hi with
    | some x, some y => some ((x <<< (4 * (hi - mid))) ||| y)
    | _, _ => none

/-- `hex% "1f"` is the natural number `0x1f`. -/
syntax (name := hexNat) "hex% " str : term

@[term_elab hexNat] def elabHexNat : TermElab := fun stx _ => do
  let some s := stx[1].isStrLit? | throwUnsupportedSyntax
  let b := s.toUTF8
  if b.size == 0 then throwError "hex%: empty numeral"
  let some n := hexValue b 0 b.size | throwError "hex%: not a hexadecimal numeral"
  return mkRawNatLit n

end CAP.Transport
