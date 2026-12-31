module
public import T31.Close15
public import T31.StarSettle

@[expose] public section
set_option maxRecDepth 8192
namespace T31.Tariff
open Search Search.Packed Search.Packed.Star CaseGeometry Words Net
noncomputable section

def flags (l f g h p : ℕ) := (f ||| g*2)*4 ||| (p+3*h)*16 ||| l
def laneNo (q : ℕ) := q%4
def f4 (q : ℕ) := q/4%2
def f7 (q : ℕ) := q/8%2
def typ (q : ℕ) := q/16%3
def height (q : ℕ) := q/48+4

theorem finite : ∀ (l : Fin 4) (f g : Fin 2) (h : Fin 5) (p : Fin 3),
    let a := flags l f g h p
    a < 256 ∧ laneNo a=l ∧ f4 a=f ∧ f7 a=g ∧ typ a=p ∧ height a=h.val+4 := by
  decide +kernel

theorem decode (t : Tables31) (c w : ℕ) {l f g h : ℕ}
    (hl : l<4) (hf : f≤1) (hg : g≤1) (hb : 4≤h ∧ h≤8) :
    let k := keyCode t l c h f g w
    let a := k%256
    k/256=w ∧ laneNo a=l ∧ f4 a=f ∧ f7 a=g ∧ typ a=location t c ∧ height a=h := by
  have x := finite ⟨l,hl⟩ ⟨f,by omega⟩ ⟨g,by omega⟩ ⟨h-4,by omega⟩ ⟨location t c,by
    have := locRange t c;omega⟩
  let r := flags l f g (h-4) (location t c)
  change r<256 ∧ laneNo r=l ∧ f4 r=f ∧ f7 r=g ∧ typ r=location t c ∧ height r=h-4+4 at x
  have e : keyCode t l c h f g w = w*256 ||| r := by
    unfold r flags keyCode
    rw [Nat.mul_comm (h-4),Nat.or_assoc,Nat.or_assoc,Nat.or_assoc]
  have z : (w*256 ||| r) / 256=w := by
    rw [show 256=2^8 by decide,Nat.or_div_two_pow,Nat.div_eq_of_lt (show r<2^8 by exact x.1),
      Nat.or_zero,Nat.mul_div_cancel _ (by decide)]
  have y : (w*256 ||| r) % 256=r := by
    rw [show 256=2^8 by decide,Nat.or_mod_two_pow,Nat.mod_eq_of_lt (show r<2^8 by exact x.1),
      Nat.mul_mod_left,Nat.zero_or]
  dsimp only
  rw [e,z,y]
  rw [show h-4+4=h by omega] at x
  exact ⟨rfl,x.2⟩
end
end T31.Tariff
