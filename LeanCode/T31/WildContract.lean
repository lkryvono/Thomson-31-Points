module
public import T31.Fold31
public import T31.OptBill

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
namespace T31.Search.Packed.Wild.Settle
open Finset
noncomputable section

def B : ℕ → ℤ
| 0 => 12835581577
| 1 => 13164789567
| 2 => 13293921396
| 3 => 13486291800
| 4 => 13559952340
| _ => 13672057304

def G : ℕ → ℤ
| 0 => -21524982681
| 1 => -8232187430
| 2 => 5127476550
| 3 => 18613768350
| _ => 32139189326

def allows (x a : ℕ) := x=a ∨ x=6 ∧ (a=2 ∨ a=3)

def Fits (x a : ℕ) :=
  if x=49 then a=14 ∨ a=21
  else x<49 ∧ allows (x/7) (a/6) ∧ allows (x%7) (a%6)

def weights : ℕ := 333790039669779377331956171327617887351945243895373204342520432925827657540891693155352965422129954387108103443833155908729867191107746772244856599296041038047889119305576270246012622781284059657538845202890096395783427163190374449643724949168751151561153831921651584612089863648987934738664587153952501728066484180961031119258288443061538423396535898315390202747645104081632405401913640463030966314510664811272432905629596085113643935196189900389093423352662780595297865602911795381011263862442682252318581192136090142146451074311833688289728459786053441907249711549418814074995614524161810908258357089242886098887001334614689982678955919914001482617517952245632128119931792354678888016663654327953683608110

def index (i j : ℕ) := max i j * (max i j + 1) / 2 + min i j
def slope (u v a t : ℕ) : ℤ :=
  if u=6 then (2*(a:ℤ)-5)*((readNat weights (16*(21*v+t)) 16:ℤ)-32768) else 0
def shift (u v a b t : ℕ) : ℤ := slope u v a t - slope v u b t
def corr (x i j k : ℕ) : ℤ :=
  if x=49 then 0 else shift (x/7) (x%7) (i/6) (i%6) (index (j/6) (k/6))

def Good (stride key fee : ℕ) : Prop :=
  ∀ x y z, x≤y → y≤z → z<50 → rank 6 ⟨x,y,z⟩=key →
  ∀ a b c, a<36 → b<36 → c<36 → Fits x a → Fits y b → Fits z c →
  1000*((fee:ℤ)-stride) + B (a/6)+B (b/6)+B (c/6) ≤ Fold31.sample.raw a b c + Fold31.add +
    1000*(corr x a b c + corr y b c a + corr z c a b)

structure Pay (t : Tables31) (r : Rates) (entries : P.Entry) : Prop where
  root : ∑ g ∈ range 5, (classCount t (g+4):ℤ)*(2522469000-G g) ≤ 1000*(r.base:ℤ)
  rate : ∀ g < 5, ∀ i < 6, 1000*(price r g i : ℤ)-2522469000+G g ≤ ((g:ℤ)+4)*B i + Fold31.q i
  line : ∀ k f, entries k f → Good r.stride k f

end
end T31.Search.Packed.Wild.Settle
