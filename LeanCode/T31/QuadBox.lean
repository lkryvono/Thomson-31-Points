module
public import Init
@[expose] public section
namespace T31.Quad
def scale : Int := 1000000000000

/-- Outward-rounded interval in multiples of 10⁻¹². -/
structure Box where
  lo : Int
  hi : Int

def pt (a : Int) : Box := ⟨a,a⟩
instance : Add Box := ⟨fun a b => ⟨a.lo+b.lo,a.hi+b.hi⟩⟩
instance : Neg Box := ⟨fun a => ⟨-a.hi,-a.lo⟩⟩
instance : Sub Box := ⟨fun a b => ⟨a.lo-b.hi,a.hi-b.lo⟩⟩
instance : Mul Box := ⟨fun a b =>
  let p := a.lo*b.lo
  let q := a.lo*b.hi
  let r := a.hi*b.lo
  let t := a.hi*b.hi
  ⟨min (min p q) (min r t) / scale, -(-max (max p q) (max r t) / scale)⟩⟩
instance (n : Nat) : OfNat Box n := ⟨pt (Int.ofNat n * scale)⟩

def recPos (a : Box) : Box :=
  ⟨(scale * scale)/a.hi,-(-(scale * scale)/a.lo)⟩

def Box.mid (a : Box) : Box := pt ((a.lo+a.hi)/2)
def Box.split (a : Box) (x : Int) : Box × Box := (⟨a.lo,x⟩,⟨x,a.hi⟩)
def Box.magnitude (a : Box) : Int := max (-a.lo) a.hi
end T31.Quad
