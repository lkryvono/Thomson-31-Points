module
meta import T31Reader
public import T31.Search

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

noncomputable section
-- For classes with a common fan, take the base map and a column of label masks per degree.
def fan31 (n x : Nat) : State31 :=
  let r := root31 x
  let o := ones31 n
  let a := Nat.mul 4294967295 o
  let labels := Nat.shiftRight x 1280
  let bits := Nat.shiftLeft n 5
  ⟨Nat.mul o r.q0,
   Nat.mul o r.q1,
   Nat.mul o r.q2,
   Nat.mul o r.q3,
   Nat.mul o r.q4,
   Nat.mul o r.q5,
   Nat.mul o r.q6,
   Nat.mul o r.q7,
   Nat.mul o r.q8,
   Nat.mul o r.q9,
   Nat.mul o r.q10,
   Nat.mul o r.q11,
   Nat.mul o r.q12,
   Nat.mul o r.q13,
   Nat.mul o r.q14,
   Nat.mul o r.q15,
   Nat.mul o r.q16,
   Nat.mul o r.q17,
   Nat.mul o r.q18,
   Nat.mul o r.q19,
   Nat.mul o r.q20,
   Nat.mul o r.q21,
   Nat.mul o r.q22,
   Nat.mul o r.q23,
   Nat.mul o r.q24,
   Nat.mul o r.q25,
   Nat.mul o r.q26,
   Nat.mul o r.q27,
   Nat.mul o r.q28,
   Nat.mul o r.q29,
   Nat.mul o r.q30,
   Nat.mul o r.h0,
   Nat.mul o r.h1,
   Nat.mul o r.h2,
   Nat.mul o r.h3,
   Nat.land a (Nat.shiftRight labels (Nat.mul bits 0)),
   Nat.land a (Nat.shiftRight labels (Nat.mul bits 1)),
   Nat.land a (Nat.shiftRight labels (Nat.mul bits 2)),
   Nat.land a (Nat.shiftRight labels (Nat.mul bits 3)),
   Nat.mul o r.cap6, a, 0, 0, 0, 0⟩

def forest31 (n : Nat) (t : Tables31) (b : Size31) (d : Data31) : Nat :=
  let roots : Run31 := ⟨fan31 n d.root, root31 0, d.tree, 0⟩
  let s := Nat.rec (motive := fun _ => Run31) roots (fun _ s => step31 t s) b.levels
  let bill := price31 t b d s
  Nat.lor (end31 s b.slots) (Nat.lor bill.bad (lookup31 b d bill.key))

end
