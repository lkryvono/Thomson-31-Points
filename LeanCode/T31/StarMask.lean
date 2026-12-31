module
meta import T31Reader
public import T31.StarRead

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 3300000
set_option maxRecDepth 4500
abbrev31 "StarMask.bin"
namespace T31.Search.Packed.Star
noncomputable section

def rootDegree (t : Tables31) : Nat :=
  if t.d8>0 then 8 else if t.d7>0 then 7 else if t.d4>0 then 4 else 5
def radius (t : Tables31) := 2^(rootDegree t+1)-1
def Job.loc (a : Job) (r : Nat) := a.tyBit a.o + a.tyBit (a.o*r)
def Job.level (a : Job) (r : Nat) := a.loc r + ((a.h+a.o*4) &&& (a.o*7))*3
def Job.query (a : Job) (r : Nat) :=
   (a.word 8 <<< 8) ||| (a.av <<< 2) ||| (a.level r <<< 4) ||| a.s.lane
def VJob.output (a : VJob) (r : Nat) :=
   let loc := a.tyBit a.o + a.tyBit (a.o*r)
   let level := loc + ((a.h+a.o*4) &&& (a.o*7))*3
   (a.word 8 <<< 8) ||| (a.av <<< 2) ||| (level <<< 4) ||| a.s.lane

variable (t : Tables31) (s : State31) (w r f g v h u m : Nat)
theorem old (x : Star31) (p : Move31) :
    rootBill t s x p (Nat.add (Nat.mul t.d8 (nat_lit 256)) (nat_lit 255)) = bill31 t s x p := by
  rw [smoothPrice]
  kernel_rfl

theorem sameError (x : Star31) (p : Move31) :
    (rootBill t s x p u).bad = (bill31 t s x p).bad := by
  rw [←old]
  kernel_rfl

theorem param :
    (rootVariable t s ⟨w,ones31 w,r,f,g,v⟩ ⟨h,0⟩ u m).key =
      (VJob.mk (instanceOf t s w r f g v h) m).output u := by kernel_rfl
theorem converted (a : Job) :
    (VJob.mk a (nat_lit 4294967295)).output u = a.query u := by kernel_rfl
theorem liftRoot (x : Star31) (p : Move31) :
    rootBill t s x p u = rootVariable t s x p u (nat_lit 4294967295) := by kernel_rfl

end
end T31.Search.Packed.Star
