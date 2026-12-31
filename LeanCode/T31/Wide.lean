module
meta import T31Reader
public import T31.Fold

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

structure Palette31 where
  bad : Nat
  amount : Nat
  target : Nat
  active : Nat
  A0 : Nat
  A1 : Nat
  A2 : Nat
  A3 : Nat
  A4 : Nat
  A5 : Nat
  A6 : Nat
  A7 : Nat
  A8 : Nat
  A9 : Nat
  A10 : Nat
  A11 : Nat
  A12 : Nat
  A13 : Nat
  A14 : Nat
  A15 : Nat
  A16 : Nat
  A17 : Nat
  A18 : Nat
  A19 : Nat
  A20 : Nat
  A21 : Nat
  A22 : Nat
  A23 : Nat
  A24 : Nat
  A25 : Nat
  A26 : Nat
  A27 : Nat
  A28 : Nat
  A29 : Nat
  A30 : Nat
  A31 : Nat
  A32 : Nat
  A33 : Nat
  A34 : Nat
  A35 : Nat
  A36 : Nat
  A37 : Nat
  A38 : Nat
  A39 : Nat
  A40 : Nat
  A41 : Nat
  A42 : Nat
  A43 : Nat
  A44 : Nat
  A45 : Nat
  A46 : Nat
  A47 : Nat
  A48 : Nat
  A49 : Nat
  B0 : Nat
  B1 : Nat
  B2 : Nat
  B3 : Nat
  B4 : Nat
  B5 : Nat
  B6 : Nat
  B7 : Nat
  B8 : Nat
  B9 : Nat
  B10 : Nat
  B11 : Nat
  B12 : Nat
  B13 : Nat
  B14 : Nat
  B15 : Nat
  B16 : Nat
  B17 : Nat
  B18 : Nat
  B19 : Nat
  B20 : Nat
  B21 : Nat
  B22 : Nat
  B23 : Nat
  B24 : Nat
  B25 : Nat
  B26 : Nat
  B27 : Nat
  B28 : Nat
  B29 : Nat
  B30 : Nat
  B31 : Nat
  B32 : Nat
  B33 : Nat
  B34 : Nat
  B35 : Nat
  B36 : Nat
  B37 : Nat
  B38 : Nat
  B39 : Nat
  B40 : Nat
  B41 : Nat
  B42 : Nat
  B43 : Nat
  B44 : Nat
  B45 : Nat
  B46 : Nat
  B47 : Nat
  B48 : Nat
  B49 : Nat
  C0 : Nat
  C1 : Nat
  C2 : Nat
  C3 : Nat
  C4 : Nat
  C5 : Nat
  C6 : Nat
  C7 : Nat
  C8 : Nat
  C9 : Nat
  C10 : Nat
  C11 : Nat
  C12 : Nat
  C13 : Nat
  C14 : Nat
  C15 : Nat
  C16 : Nat
  C17 : Nat
  C18 : Nat
  C19 : Nat
  C20 : Nat
  C21 : Nat
  C22 : Nat
  C23 : Nat
  C24 : Nat
  C25 : Nat
  C26 : Nat
  C27 : Nat
  C28 : Nat
  C29 : Nat
  C30 : Nat
  C31 : Nat
  C32 : Nat
  C33 : Nat
  C34 : Nat
  C35 : Nat
  C36 : Nat
  C37 : Nat
  C38 : Nat
  C39 : Nat
  C40 : Nat
  C41 : Nat
  C42 : Nat
  C43 : Nat
  C44 : Nat
  C45 : Nat
  C46 : Nat
  C47 : Nat
  C48 : Nat
  C49 : Nat

noncomputable section

def getA31 (p : Palette31) (i : Nat) : Nat :=
  (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec p.A0 (Bool.rec p.A1 p.A2 (Nat.ble 2 i)) (Nat.ble 1 i)) (Bool.rec p.A3 (Bool.rec p.A4 p.A5 (Nat.ble 5 i)) (Nat.ble 4 i)) (Nat.ble 3 i)) (Bool.rec (Bool.rec p.A6 (Bool.rec p.A7 p.A8 (Nat.ble 8 i)) (Nat.ble 7 i)) (Bool.rec p.A9 (Bool.rec p.A10 p.A11 (Nat.ble 11 i)) (Nat.ble 10 i)) (Nat.ble 9 i)) (Nat.ble 6 i)) (Bool.rec (Bool.rec (Bool.rec p.A12 (Bool.rec p.A13 p.A14 (Nat.ble 14 i)) (Nat.ble 13 i)) (Bool.rec p.A15 (Bool.rec p.A16 p.A17 (Nat.ble 17 i)) (Nat.ble 16 i)) (Nat.ble 15 i)) (Bool.rec (Bool.rec p.A18 (Bool.rec p.A19 p.A20 (Nat.ble 20 i)) (Nat.ble 19 i)) (Bool.rec (Bool.rec p.A21 p.A22 (Nat.ble 22 i)) (Bool.rec p.A23 p.A24 (Nat.ble 24 i)) (Nat.ble 23 i)) (Nat.ble 21 i)) (Nat.ble 18 i)) (Nat.ble 12 i)) (Bool.rec (Bool.rec (Bool.rec (Bool.rec p.A25 (Bool.rec p.A26 p.A27 (Nat.ble 27 i)) (Nat.ble 26 i)) (Bool.rec p.A28 (Bool.rec p.A29 p.A30 (Nat.ble 30 i)) (Nat.ble 29 i)) (Nat.ble 28 i)) (Bool.rec (Bool.rec p.A31 (Bool.rec p.A32 p.A33 (Nat.ble 33 i)) (Nat.ble 32 i)) (Bool.rec (Bool.rec p.A34 p.A35 (Nat.ble 35 i)) (Bool.rec p.A36 p.A37 (Nat.ble 37 i)) (Nat.ble 36 i)) (Nat.ble 34 i)) (Nat.ble 31 i)) (Bool.rec (Bool.rec (Bool.rec p.A38 (Bool.rec p.A39 p.A40 (Nat.ble 40 i)) (Nat.ble 39 i)) (Bool.rec p.A41 (Bool.rec p.A42 p.A43 (Nat.ble 43 i)) (Nat.ble 42 i)) (Nat.ble 41 i)) (Bool.rec (Bool.rec p.A44 (Bool.rec p.A45 p.A46 (Nat.ble 46 i)) (Nat.ble 45 i)) (Bool.rec (Bool.rec p.A47 p.A48 (Nat.ble 48 i)) (Bool.rec p.A49 0 (Nat.ble 50 i)) (Nat.ble 49 i)) (Nat.ble 47 i)) (Nat.ble 44 i)) (Nat.ble 38 i)) (Nat.ble 25 i))

def getB31 (p : Palette31) (i : Nat) : Nat :=
  (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec p.B0 (Bool.rec p.B1 p.B2 (Nat.ble 2 i)) (Nat.ble 1 i)) (Bool.rec p.B3 (Bool.rec p.B4 p.B5 (Nat.ble 5 i)) (Nat.ble 4 i)) (Nat.ble 3 i)) (Bool.rec (Bool.rec p.B6 (Bool.rec p.B7 p.B8 (Nat.ble 8 i)) (Nat.ble 7 i)) (Bool.rec p.B9 (Bool.rec p.B10 p.B11 (Nat.ble 11 i)) (Nat.ble 10 i)) (Nat.ble 9 i)) (Nat.ble 6 i)) (Bool.rec (Bool.rec (Bool.rec p.B12 (Bool.rec p.B13 p.B14 (Nat.ble 14 i)) (Nat.ble 13 i)) (Bool.rec p.B15 (Bool.rec p.B16 p.B17 (Nat.ble 17 i)) (Nat.ble 16 i)) (Nat.ble 15 i)) (Bool.rec (Bool.rec p.B18 (Bool.rec p.B19 p.B20 (Nat.ble 20 i)) (Nat.ble 19 i)) (Bool.rec (Bool.rec p.B21 p.B22 (Nat.ble 22 i)) (Bool.rec p.B23 p.B24 (Nat.ble 24 i)) (Nat.ble 23 i)) (Nat.ble 21 i)) (Nat.ble 18 i)) (Nat.ble 12 i)) (Bool.rec (Bool.rec (Bool.rec (Bool.rec p.B25 (Bool.rec p.B26 p.B27 (Nat.ble 27 i)) (Nat.ble 26 i)) (Bool.rec p.B28 (Bool.rec p.B29 p.B30 (Nat.ble 30 i)) (Nat.ble 29 i)) (Nat.ble 28 i)) (Bool.rec (Bool.rec p.B31 (Bool.rec p.B32 p.B33 (Nat.ble 33 i)) (Nat.ble 32 i)) (Bool.rec (Bool.rec p.B34 p.B35 (Nat.ble 35 i)) (Bool.rec p.B36 p.B37 (Nat.ble 37 i)) (Nat.ble 36 i)) (Nat.ble 34 i)) (Nat.ble 31 i)) (Bool.rec (Bool.rec (Bool.rec p.B38 (Bool.rec p.B39 p.B40 (Nat.ble 40 i)) (Nat.ble 39 i)) (Bool.rec p.B41 (Bool.rec p.B42 p.B43 (Nat.ble 43 i)) (Nat.ble 42 i)) (Nat.ble 41 i)) (Bool.rec (Bool.rec p.B44 (Bool.rec p.B45 p.B46 (Nat.ble 46 i)) (Nat.ble 45 i)) (Bool.rec (Bool.rec p.B47 p.B48 (Nat.ble 48 i)) (Bool.rec p.B49 0 (Nat.ble 50 i)) (Nat.ble 49 i)) (Nat.ble 47 i)) (Nat.ble 44 i)) (Nat.ble 38 i)) (Nat.ble 25 i))

def getC31 (p : Palette31) (i : Nat) : Nat :=
  (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec p.C0 (Bool.rec p.C1 p.C2 (Nat.ble 2 i)) (Nat.ble 1 i)) (Bool.rec p.C3 (Bool.rec p.C4 p.C5 (Nat.ble 5 i)) (Nat.ble 4 i)) (Nat.ble 3 i)) (Bool.rec (Bool.rec p.C6 (Bool.rec p.C7 p.C8 (Nat.ble 8 i)) (Nat.ble 7 i)) (Bool.rec p.C9 (Bool.rec p.C10 p.C11 (Nat.ble 11 i)) (Nat.ble 10 i)) (Nat.ble 9 i)) (Nat.ble 6 i)) (Bool.rec (Bool.rec (Bool.rec p.C12 (Bool.rec p.C13 p.C14 (Nat.ble 14 i)) (Nat.ble 13 i)) (Bool.rec p.C15 (Bool.rec p.C16 p.C17 (Nat.ble 17 i)) (Nat.ble 16 i)) (Nat.ble 15 i)) (Bool.rec (Bool.rec p.C18 (Bool.rec p.C19 p.C20 (Nat.ble 20 i)) (Nat.ble 19 i)) (Bool.rec (Bool.rec p.C21 p.C22 (Nat.ble 22 i)) (Bool.rec p.C23 p.C24 (Nat.ble 24 i)) (Nat.ble 23 i)) (Nat.ble 21 i)) (Nat.ble 18 i)) (Nat.ble 12 i)) (Bool.rec (Bool.rec (Bool.rec (Bool.rec p.C25 (Bool.rec p.C26 p.C27 (Nat.ble 27 i)) (Nat.ble 26 i)) (Bool.rec p.C28 (Bool.rec p.C29 p.C30 (Nat.ble 30 i)) (Nat.ble 29 i)) (Nat.ble 28 i)) (Bool.rec (Bool.rec p.C31 (Bool.rec p.C32 p.C33 (Nat.ble 33 i)) (Nat.ble 32 i)) (Bool.rec (Bool.rec p.C34 p.C35 (Nat.ble 35 i)) (Bool.rec p.C36 p.C37 (Nat.ble 37 i)) (Nat.ble 36 i)) (Nat.ble 34 i)) (Nat.ble 31 i)) (Bool.rec (Bool.rec (Bool.rec p.C38 (Bool.rec p.C39 p.C40 (Nat.ble 40 i)) (Nat.ble 39 i)) (Bool.rec p.C41 (Bool.rec p.C42 p.C43 (Nat.ble 43 i)) (Nat.ble 42 i)) (Nat.ble 41 i)) (Bool.rec (Bool.rec p.C44 (Bool.rec p.C45 p.C46 (Nat.ble 46 i)) (Nat.ble 45 i)) (Bool.rec (Bool.rec p.C47 p.C48 (Nat.ble 48 i)) (Bool.rec p.C49 0 (Nat.ble 50 i)) (Nat.ble 49 i)) (Nat.ble 47 i)) (Nat.ble 44 i)) (Nat.ble 38 i)) (Nat.ble 25 i))

circuit31 "Wide.bin"

def payWide (t : FoldTable31) (s : State31) (tape size : Nat) : Nat :=
  let n := Nat.land tape 4294967295
  let a := Nat.shiftRight tape 32
  let b := Nat.shiftRight a 393216
  let c := Nat.shiftRight b 3932160
  let d := Nat.shiftRight c 786432
  let h : FoldHints31 := ⟨Nat.land a (mask31 393216),Nat.land b (mask31 3932160),
    0,Nat.land c (mask31 786432)⟩
  let p := wideColors s h t
  let q := Nat.rec (motive := fun _ => Lookup31) ⟨0,0,d⟩ (fun _ x => wideTally p x) n
  let check := wideClose p q ⟨mask31 (Nat.mul 64 size)⟩
  Nat.lor check (Nat.lor (Nat.sub size 4096) q.slice)

def checkWide (t : Tables31) (b : Size31) (d : Data31)
    (costs route stages cuts tape : Nat) : Nat :=
  let s := levels31 t d b.levels
  let paid := trim31 {s.archive with active := s.archive.paid}
  let x := down31 paid (ones31 s.slots) route stages
  let initial := Nat.lor x.bad (Nat.xor x.active (mask31 (Nat.mul 32 cuts)))
  let f := payWide (faceTable31 costs) x tape cuts
  Nat.lor (check31 t b d) (Nat.lor initial f)

end
