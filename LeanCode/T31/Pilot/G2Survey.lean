module
public import T31.Certificates.Pilot.G2Turn0K0
public import T31.Certificates.Pilot.G2Turn1K0
public import T31.Certificates.Pilot.G2Turn2K0
public import T31.Certificates.Pilot.G2Turn2K12288
public import T31.Certificates.Pilot.G2Turn3K0
public import T31.Certificates.Pilot.G2Turn3K12288
public import T31.Certificates.Pilot.G2Turn3K24576
public import T31.Certificates.Pilot.G2Turn3K36864
public import T31.Certificates.Pilot.G2Turn3K49152
public import T31.Certificates.Pilot.G2Turn3K61440
public import T31.Certificates.Pilot.G2Turn3K73728
public import T31.Certificates.Pilot.G2Turn4K0
public import T31.Certificates.Pilot.G2Turn4K12288
public import T31.Certificates.Pilot.G2Turn4K24576
public import T31.Certificates.Pilot.G2Turn4K36864
public import T31.Certificates.Pilot.G2Turn4K49152
public import T31.Certificates.Pilot.G2Turn4K61440
public import T31.Certificates.Pilot.G2Turn4K73728
public import T31.Certificates.Pilot.G2Turn4K86016
public import T31.Certificates.Pilot.G2Turn4K98304
public import T31.Certificates.Pilot.G2Turn4K110592
public import T31.Certificates.Pilot.G2Turn4K122880
public import T31.Certificates.Pilot.G2Turn4K135168
public import T31.Certificates.Pilot.G2Turn4K147456
public import T31.Certificates.Pilot.G2Turn4K159744
public import T31.Certificates.Pilot.G2Turn4K172032
public import T31.Certificates.Pilot.G2Turn4K184320
public import T31.Certificates.Pilot.G2Turn4K196608
public import T31.Certificates.Pilot.G2Turn4K208896
public import T31.Certificates.Pilot.G2Turn4K221184
public import T31.Certificates.Pilot.G2Turn4K233472
public import T31.Certificates.Pilot.G2Turn4K245760
public import T31.Certificates.Pilot.G2Turn4K258048
public import T31.Certificates.Pilot.G2Turn4K270336
public import T31.Certificates.Pilot.G2Turn4K282624
public import T31.Certificates.Pilot.G2Turn4K294912
public import T31.Certificates.Pilot.G2Turn4K307200
public import T31.Certificates.Pilot.G2Turn4K319488
public import T31.Certificates.Pilot.G2Turn4K331776
public import T31.Certificates.Pilot.G2Turn4K344064
public import T31.Certificates.Pilot.G2Turn4K356352
public import T31.Certificates.Pilot.G2Turn4K368640
public import T31.Certificates.Pilot.G2Turn4K380928
public import T31.Certificates.Pilot.G2Turn5K0

/-!
# The directory of the stars

The degrees of the neighbours of a vertex, in cyclic order, form a word. `universal` says that the
directory contains every word that is possible, for each degree of the central vertex.
-/

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 35000
open T31 T31.Slip Receipt31 G16.Bridge G16.Production T31.Search.Surface.Invoice
namespace G16.Bridge.Check
noncomputable section
private theorem survey0 : interval (fun x => Possible 0 x → Located directory 0 x) 0 625 := fullTurn0K0
private theorem survey1 : interval (fun x => Possible 1 x → Located directory 1 x) 0 3125 := fullTurn1K0
private theorem survey2 : interval (fun x => Possible 2 x → Located directory 2 x) 0 15625 := (Check.join (n:=12288) (b:=12288) rfl fullTurn2K0 fullTurn2K12288)
private theorem survey3 : interval (fun x => Possible 3 x → Located directory 3 x) 0 78125 := (Check.join (n:=36864) (b:=36864) rfl (Check.join (n:=12288) (b:=12288) rfl fullTurn3K0 (Check.join (n:=12288) (b:=24576) rfl fullTurn3K12288 fullTurn3K24576)) (Check.join (n:=24576) (b:=61440) rfl (Check.join (n:=12288) (b:=49152) rfl fullTurn3K36864 fullTurn3K49152) (Check.join (n:=12288) (b:=73728) rfl fullTurn3K61440 fullTurn3K73728)))
private theorem survey4 : interval (fun x => Possible 4 x → Located directory 4 x) 0 390625 := (Check.join (n:=196608) (b:=196608) rfl (Check.join (n:=98304) (b:=98304) rfl (Check.join (n:=49152) (b:=49152) rfl (Check.join (n:=24576) (b:=24576) rfl (Check.join (n:=12288) (b:=12288) rfl fullTurn4K0 fullTurn4K12288) (Check.join (n:=12288) (b:=36864) rfl fullTurn4K24576 fullTurn4K36864)) (Check.join (n:=24576) (b:=73728) rfl (Check.join (n:=12288) (b:=61440) rfl fullTurn4K49152 fullTurn4K61440) (Check.join (n:=12288) (b:=86016) rfl fullTurn4K73728 fullTurn4K86016))) (Check.join (n:=49152) (b:=147456) rfl (Check.join (n:=24576) (b:=122880) rfl (Check.join (n:=12288) (b:=110592) rfl fullTurn4K98304 fullTurn4K110592) (Check.join (n:=12288) (b:=135168) rfl fullTurn4K122880 fullTurn4K135168)) (Check.join (n:=24576) (b:=172032) rfl (Check.join (n:=12288) (b:=159744) rfl fullTurn4K147456 fullTurn4K159744) (Check.join (n:=12288) (b:=184320) rfl fullTurn4K172032 fullTurn4K184320)))) (Check.join (n:=98304) (b:=294912) rfl (Check.join (n:=49152) (b:=245760) rfl (Check.join (n:=24576) (b:=221184) rfl (Check.join (n:=12288) (b:=208896) rfl fullTurn4K196608 fullTurn4K208896) (Check.join (n:=12288) (b:=233472) rfl fullTurn4K221184 fullTurn4K233472)) (Check.join (n:=24576) (b:=270336) rfl (Check.join (n:=12288) (b:=258048) rfl fullTurn4K245760 fullTurn4K258048) (Check.join (n:=12288) (b:=282624) rfl fullTurn4K270336 fullTurn4K282624))) (Check.join (n:=49152) (b:=344064) rfl (Check.join (n:=24576) (b:=319488) rfl (Check.join (n:=12288) (b:=307200) rfl fullTurn4K294912 fullTurn4K307200) (Check.join (n:=12288) (b:=331776) rfl fullTurn4K319488 fullTurn4K331776)) (Check.join (n:=24576) (b:=368640) rfl (Check.join (n:=12288) (b:=356352) rfl fullTurn4K344064 fullTurn4K356352) (Check.join (n:=12288) (b:=380928) rfl fullTurn4K368640 fullTurn4K380928)))))
private theorem survey5 : interval (frequency directory) 0 11838 := fullTurn5K0
public theorem universal : Universal directory := by
  refine ⟨?_,survey5⟩
  intro d h
  interval_cases d
  · exact survey0
  · exact survey1
  · exact survey2
  · exact survey3
  · exact survey4
end
end G16.Bridge.Check
