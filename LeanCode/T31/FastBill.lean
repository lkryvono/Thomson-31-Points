module
public import T31.QuickInvoice
@[expose] public section
noncomputable section
namespace T31.Search.Surface.Invoice
open T31.Net Packed Packed.Pilot T31.CaseGeometry T31.Tariff
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 22000

structure Rolls where
  B : Nat → Nat
  K : Nat → Nat
  col : Nat → Nat → Nat

def Rolls.menu (a : Rolls) : Menu :=
  ⟨a.B,fun l h w => amount (a.K l) h w (a.col l)⟩
def Rolls.charge (a : Rolls) (l h v : Nat) :=
  let k := Nat.add (bif Nat.beq (a.K l) 4 then start4 h else start5 h) v
  Nat.land (Nat.shiftRight (a.col l (Nat.div k 256)) (Nat.mul (Nat.mod k 256) 64)) 18446744073709551615
def Rolls.bill (a : Rolls) (r b l site h v k : Nat) :=
  bif Nat.beq l 0 then
    let x := Nat.mul 840 (a.charge 1 h v)
    bif Nat.beq site 0 then Nat.mul b x else bif Nat.beq h r then 0 else
      bif Nat.beq site 1 then Nat.div (Nat.mul b x) (bif Nat.beq k 0 then 1 else k)
      else bif Nat.beq k 0 then x else 0
  else a.charge l h v
def Rolls.basis (a : Rolls) (l : Nat) := bif Nat.beq l 0 then Nat.mul 840 (a.B 1) else a.B l
def Rolls.test (a : Rolls) (r b q fee : Nat) :=
  let z := Nat.mod q 256
  let l := Nat.mod z 4
  let h := Nat.add (Nat.div z 48) 4
  let i := Nat.mod (Nat.div z 16) 3
  fill (a.K (bif Nat.beq l 0 then 1 else l)) r (Nat.mod (Nat.div z 4) 2)
    (Nat.mod (Nat.div z 8) 2)
    (fun v k => Nat.ble (Nat.mul (a.basis l) fee) (Nat.mul 10000000 (a.bill r b l i h v k)))
    h (Nat.div q 256) 1 0 0
variable {a : Rolls} {r b : Nat} {t : Tables31}
theorem bool_if {x y u v : Nat} :
  (bif Nat.beq x y then u else v) = (if x=y then u else v) := by
  by_cases e : x=y
  · simp [e]
  · simp [e,show Nat.beq x y=false from Bool.eq_false_iff.mpr (fun z => e (Nat.beq_eq.mp z))]
theorem priceEq (a : Rolls) (t : Tables31) (l i h w : Nat) :
    a.bill (center t) (classCount t (center t)) l i h
      (base (a.K (bif Nat.beq l 0 then 1 else l)) h w) (occurrences (center t) h w) =
    (a.menu.account t).cost l i h w := by
  have den (k : Nat) : (if k=0 then 1 else k)=max k 1 := by split <;> omega
  unfold Rolls.bill Menu.account Rolls.menu rootCost
  simp only [bool_if,den]
  by_cases hl : l=0
  · subst l; rfl
  · simp only [hl,if_false,max_eq_left (show 1 ≤ l by omega)]
    rfl
theorem testOK (er : r=center t) (eb : b=classCount t r) {q fee : Nat}
    (h : a.test r b q fee=true) : (a.menu.account t).test q fee=true := by
  subst r b
  apply fill_ok h
  intro w
  simp only [Nat.one_mul,Nat.zero_add]
  rw [priceEq]
  exact id

def Rolls.strip (a : Rolls) (r b x first n : Nat) :=
  (List.range n).all fun j =>
    let v := Dictionary.pick 64 x (Nat.add first j)
    let fee := Nat.land (Nat.shiftRight v 29) 16777215
    Nat.beq fee 0 || a.test r b (Nat.land v 536870911) fee

theorem packed {x i j : Nat} (er : r=center t) (eb : b=classCount t r)
    (n : Nat) (s : i+n=j) (h : a.strip r b x i n=true) :
    RangeOK (a.menu.account t) x i j := by
  apply slice n s
  apply List.all_eq_true.mpr
  intro k hk
  let v := Dictionary.pick 64 x (i+k)
  have e : Nat.beq (field v 29 24) 0 || a.test r b (Nat.land v 536870911) (field v 29 24) :=
    List.all_eq_true.mp h k hk
  unfold tick
  rw [Bool.or_eq_true_iff] at e ⊢
  rcases e with e|e
  · exact Or.inl e
  · right
    have d : field v 0 29 = Nat.land v 536870911 := by
      unfold field
      rw [Nat.shiftRight_zero]
      rfl
    change (a.menu.account t).test (field v 0 29) (field v 29 24)=true
    rw [d]
    exact testOK er eb e
theorem collect {ks : List Nat} (er : r=center t) (eb : b=classCount t r)
    (h : ks.all (fun k => a.test r b k 10000001)=true) :
    ks.all (fun k => (a.menu.account t).test k 10000001)=true :=
  List.all_eq_true.mpr (fun k hk => testOK er eb (List.all_eq_true.mp h k hk))
end T31.Search.Surface.Invoice
end
