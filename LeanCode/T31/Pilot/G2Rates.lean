module
public import T31.Signs
@[expose] public section
noncomputable section
namespace G16.Bridge.Check
open T31 T31.Words T31.Slip T31.Face T31.CaseGeometry T31.Assembly T31.Rims T31.Census Finset
open T31.Search.Surface.Invoice Production Receipt31
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 22000

def earn (hard : Bool) (w : ℕ) := bif hard then charge w else raw w
def Angles (M : Menu) (l w price : ℕ) :=
  ∀ k<center w+4, ∀ rev, M.fee l (center w+4) (turned w k rev) ≤ price

def angles (M : Menu) (l : ℕ) (hard : Bool) (w : ℕ) :=
  pin w fun x =>
    pin (earn hard x) fun p =>
      pin (center x+4) fun n =>
        T31.Lanes.every (fun k => pin k fun j =>
          Nat.ble (M.fee l n (turned x j false)) p &&
          Nat.ble (M.fee l n (turned x j true)) p) n
def Rates (M : Menu) (l : ℕ) (hard : Bool) (rows : Blocks) :=
  ∀ w, posted rows w → Angles M l w (earn hard w)

theorem rates {M : Menu} {l : ℕ} {hard : Bool} {rows : Blocks}
    (h : rows.all (holds (angles M l hard))=true) : Rates M l hard rows := by
  intro w hw k hk r
  have v := any_word h hw
  simp only [angles,pin_eq] at v
  have u := T31.Lanes.all_true v k hk
  rw [Bool.and_eq_true,Nat.ble_eq,Nat.ble_eq] at u
  cases r
  · exact u.1
  · exact u.2

theorem cons {f : ℕ → Bool} {x : ℕ × ℕ} {xs : Blocks}
    (a : holds f x=true) (b : xs.all (holds f)=true) :
    (x::xs).all (holds f)=true := Slip.pack a b

end G16.Bridge.Check
end
