module
meta import T31Reader
public import T31.FoldBase

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

structure Lookup31 where
  found : Nat
  fees : Nat
  slice : Nat

structure Pay31 where
  maps : State31
  remaining : Nat
  tape : Nat
  bad : Nat

noncomputable section

def faceTable31 (t : Nat) : FoldTable31 :=
  ⟨Nat.land t 4294967295, Nat.land (Nat.shiftRight t 32) (mask31 768),
    Nat.land (Nat.shiftRight t 800) 4294967295, Nat.shiftRight t 832⟩

-- The external price assertion gives the fee on each supplied 18-bit key.
-- One key is compared to 4096 requests simultaneously, in 32-bit cells.
def direct31 (keys slice count : Nat) : Lookup31 :=
  let o := ones31 4096
  let k := Nat.land keys (Nat.mul o 262143)
  let guardBits := Nat.mul o 2147483647
  Nat.rec (motive := fun _ => Lookup31) ⟨0,0,slice⟩ (fun _ s =>
    let key := Nat.land s.slice 262143
    let fee := Nat.land (Nat.shiftRight s.slice 18) 1048575
    let diff := Nat.xor k (Nat.mul o key)
    let hit := Nat.xor o (Nat.land o (Nat.shiftRight (Nat.add diff guardBits) 31))
    ⟨Nat.lor s.found hit, Nat.lor s.fees (Nat.mul hit fee), Nat.shiftRight s.slice 40⟩) count

def payPacket31 (t : FoldTable31) (s : Pay31) : Pay31 :=
  let count := Nat.land s.tape 4294967295
  let a := Nat.shiftRight s.tape 32
  let b := Nat.shiftRight a 6144
  let c := Nat.shiftRight b 61440
  let d := Nat.shiftRight c 512
  let e := Nat.shiftRight d 12288
  let points := faces31 s.maps ⟨Nat.land a (mask31 6144),Nat.land b (mask31 61440),
    Nat.land c (mask31 512),Nat.land d (mask31 12288)⟩ t
  let bits := Nat.mul 40 count
  let priced := direct31 points.keys (Nat.land e (mask31 bits)) count
  let err := Nat.lor (Nat.xor priced.found (ones31 4096)) (retire31 points ⟨priced.fees⟩)
  -- A short final tail is covered by the last 64 entries overlapping the prior packet.
  let take := Bool.rec 64 (Nat.min 64 (Nat.sub s.remaining 64)) (Nat.ble 65 s.remaining)
  ⟨nextPacket31 s.maps ⟨Nat.mul 32 take⟩, Nat.sub s.remaining take, Nat.shiftRight e bits,
    Nat.lor s.bad (Nat.lor (Nat.sub 64 s.remaining) err)⟩

def payment31 (s : Run31) (costs route stages cuts tape packets : Nat) : Pay31 :=
  let paid := trim31 {s.archive with active := s.archive.paid}
  let x := down31 paid (ones31 s.slots) route stages
  let initial := Nat.lor x.bad (Nat.xor x.active (mask31 (Nat.mul 32 cuts)))
  Nat.rec (motive := fun _ => Pay31) ⟨x,cuts,tape,initial⟩
    (fun _ p => payPacket31 (faceTable31 costs) p) packets

def allPaid31 (s : Pay31) : Nat :=
  Nat.lor s.bad (Nat.lor s.remaining (Nat.lor s.maps.active s.tape))

-- Check and pay in one reduction, sharing the generated archive.
def full31 (t : Tables31) (b : Size31) (d : Data31)
    (costs route stages cuts tape packets : Nat) : Nat :=
  let s := levels31 t d b.levels
  let p := payment31 s costs route stages cuts tape packets
  Nat.lor (check31 t b d) (allPaid31 p)

end
