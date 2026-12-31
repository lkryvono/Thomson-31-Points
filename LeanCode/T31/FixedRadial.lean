module
import all T31.Check
import all T31.IvCosts
import all T31.AuxRad
public import T31.Dshared
public import T31.Certificates.Rows.Rows0
public import T31.Certificates.Rows.Rows1
public import T31.Certificates.Rows.Rows2
public import T31.Certificates.Rows.Rows3

@[expose] public section

set_option Elab.async false
set_option maxHeartbeats 3500000
namespace T31.One.Lane
open Cert Cert.Z
theorem allsamples (i : ℕ) (h : i < 1149) : sample i = true := by
  by_cases h0 : i < 24
  · have u := forall_ok block0 (i-0) (by omega)
    change sample (0+(i-0)) = true at u
    rwa [Nat.add_sub_of_le (by omega : 0 ≤ i)] at u
  by_cases h24 : i < 48
  · have u := forall_ok block24 (i-24) (by omega)
    change sample (24+(i-24)) = true at u
    rwa [Nat.add_sub_of_le (by omega : 24 ≤ i)] at u
  by_cases h48 : i < 72
  · have u := forall_ok block48 (i-48) (by omega)
    change sample (48+(i-48)) = true at u
    rwa [Nat.add_sub_of_le (by omega : 48 ≤ i)] at u
  by_cases h72 : i < 96
  · have u := forall_ok block72 (i-72) (by omega)
    change sample (72+(i-72)) = true at u
    rwa [Nat.add_sub_of_le (by omega : 72 ≤ i)] at u
  by_cases h96 : i < 120
  · have u := forall_ok block96 (i-96) (by omega)
    change sample (96+(i-96)) = true at u
    rwa [Nat.add_sub_of_le (by omega : 96 ≤ i)] at u
  by_cases h120 : i < 144
  · have u := forall_ok block120 (i-120) (by omega)
    change sample (120+(i-120)) = true at u
    rwa [Nat.add_sub_of_le (by omega : 120 ≤ i)] at u
  by_cases h144 : i < 168
  · have u := forall_ok block144 (i-144) (by omega)
    change sample (144+(i-144)) = true at u
    rwa [Nat.add_sub_of_le (by omega : 144 ≤ i)] at u
  by_cases h168 : i < 192
  · have u := forall_ok block168 (i-168) (by omega)
    change sample (168+(i-168)) = true at u
    rwa [Nat.add_sub_of_le (by omega : 168 ≤ i)] at u
  by_cases h192 : i < 216
  · have u := forall_ok block192 (i-192) (by omega)
    change sample (192+(i-192)) = true at u
    rwa [Nat.add_sub_of_le (by omega : 192 ≤ i)] at u
  by_cases h216 : i < 240
  · have u := forall_ok block216 (i-216) (by omega)
    change sample (216+(i-216)) = true at u
    rwa [Nat.add_sub_of_le (by omega : 216 ≤ i)] at u
  by_cases h240 : i < 264
  · have u := forall_ok block240 (i-240) (by omega)
    change sample (240+(i-240)) = true at u
    rwa [Nat.add_sub_of_le (by omega : 240 ≤ i)] at u
  by_cases h264 : i < 288
  · have u := forall_ok block264 (i-264) (by omega)
    change sample (264+(i-264)) = true at u
    rwa [Nat.add_sub_of_le (by omega : 264 ≤ i)] at u
  by_cases h288 : i < 312
  · have u := forall_ok block288 (i-288) (by omega)
    change sample (288+(i-288)) = true at u
    rwa [Nat.add_sub_of_le (by omega : 288 ≤ i)] at u
  by_cases h312 : i < 336
  · have u := forall_ok block312 (i-312) (by omega)
    change sample (312+(i-312)) = true at u
    rwa [Nat.add_sub_of_le (by omega : 312 ≤ i)] at u
  by_cases h336 : i < 360
  · have u := forall_ok block336 (i-336) (by omega)
    change sample (336+(i-336)) = true at u
    rwa [Nat.add_sub_of_le (by omega : 336 ≤ i)] at u
  by_cases h360 : i < 384
  · have u := forall_ok block360 (i-360) (by omega)
    change sample (360+(i-360)) = true at u
    rwa [Nat.add_sub_of_le (by omega : 360 ≤ i)] at u
  by_cases h384 : i < 408
  · have u := forall_ok block384 (i-384) (by omega)
    change sample (384+(i-384)) = true at u
    rwa [Nat.add_sub_of_le (by omega : 384 ≤ i)] at u
  by_cases h408 : i < 432
  · have u := forall_ok block408 (i-408) (by omega)
    change sample (408+(i-408)) = true at u
    rwa [Nat.add_sub_of_le (by omega : 408 ≤ i)] at u
  by_cases h432 : i < 456
  · have u := forall_ok block432 (i-432) (by omega)
    change sample (432+(i-432)) = true at u
    rwa [Nat.add_sub_of_le (by omega : 432 ≤ i)] at u
  by_cases h456 : i < 480
  · have u := forall_ok block456 (i-456) (by omega)
    change sample (456+(i-456)) = true at u
    rwa [Nat.add_sub_of_le (by omega : 456 ≤ i)] at u
  by_cases h480 : i < 504
  · have u := forall_ok block480 (i-480) (by omega)
    change sample (480+(i-480)) = true at u
    rwa [Nat.add_sub_of_le (by omega : 480 ≤ i)] at u
  by_cases h504 : i < 528
  · have u := forall_ok block504 (i-504) (by omega)
    change sample (504+(i-504)) = true at u
    rwa [Nat.add_sub_of_le (by omega : 504 ≤ i)] at u
  by_cases h528 : i < 552
  · have u := forall_ok block528 (i-528) (by omega)
    change sample (528+(i-528)) = true at u
    rwa [Nat.add_sub_of_le (by omega : 528 ≤ i)] at u
  by_cases h552 : i < 576
  · have u := forall_ok block552 (i-552) (by omega)
    change sample (552+(i-552)) = true at u
    rwa [Nat.add_sub_of_le (by omega : 552 ≤ i)] at u
  by_cases h576 : i < 600
  · have u := forall_ok block576 (i-576) (by omega)
    change sample (576+(i-576)) = true at u
    rwa [Nat.add_sub_of_le (by omega : 576 ≤ i)] at u
  by_cases h600 : i < 624
  · have u := forall_ok block600 (i-600) (by omega)
    change sample (600+(i-600)) = true at u
    rwa [Nat.add_sub_of_le (by omega : 600 ≤ i)] at u
  by_cases h624 : i < 648
  · have u := forall_ok block624 (i-624) (by omega)
    change sample (624+(i-624)) = true at u
    rwa [Nat.add_sub_of_le (by omega : 624 ≤ i)] at u
  by_cases h648 : i < 672
  · have u := forall_ok block648 (i-648) (by omega)
    change sample (648+(i-648)) = true at u
    rwa [Nat.add_sub_of_le (by omega : 648 ≤ i)] at u
  by_cases h672 : i < 696
  · have u := forall_ok block672 (i-672) (by omega)
    change sample (672+(i-672)) = true at u
    rwa [Nat.add_sub_of_le (by omega : 672 ≤ i)] at u
  by_cases h696 : i < 720
  · have u := forall_ok block696 (i-696) (by omega)
    change sample (696+(i-696)) = true at u
    rwa [Nat.add_sub_of_le (by omega : 696 ≤ i)] at u
  by_cases h720 : i < 744
  · have u := forall_ok block720 (i-720) (by omega)
    change sample (720+(i-720)) = true at u
    rwa [Nat.add_sub_of_le (by omega : 720 ≤ i)] at u
  by_cases h744 : i < 768
  · have u := forall_ok block744 (i-744) (by omega)
    change sample (744+(i-744)) = true at u
    rwa [Nat.add_sub_of_le (by omega : 744 ≤ i)] at u
  by_cases h768 : i < 792
  · have u := forall_ok block768 (i-768) (by omega)
    change sample (768+(i-768)) = true at u
    rwa [Nat.add_sub_of_le (by omega : 768 ≤ i)] at u
  by_cases h792 : i < 816
  · have u := forall_ok block792 (i-792) (by omega)
    change sample (792+(i-792)) = true at u
    rwa [Nat.add_sub_of_le (by omega : 792 ≤ i)] at u
  by_cases h816 : i < 840
  · have u := forall_ok block816 (i-816) (by omega)
    change sample (816+(i-816)) = true at u
    rwa [Nat.add_sub_of_le (by omega : 816 ≤ i)] at u
  by_cases h840 : i < 864
  · have u := forall_ok block840 (i-840) (by omega)
    change sample (840+(i-840)) = true at u
    rwa [Nat.add_sub_of_le (by omega : 840 ≤ i)] at u
  by_cases h864 : i < 888
  · have u := forall_ok block864 (i-864) (by omega)
    change sample (864+(i-864)) = true at u
    rwa [Nat.add_sub_of_le (by omega : 864 ≤ i)] at u
  by_cases h888 : i < 912
  · have u := forall_ok block888 (i-888) (by omega)
    change sample (888+(i-888)) = true at u
    rwa [Nat.add_sub_of_le (by omega : 888 ≤ i)] at u
  by_cases h912 : i < 936
  · have u := forall_ok block912 (i-912) (by omega)
    change sample (912+(i-912)) = true at u
    rwa [Nat.add_sub_of_le (by omega : 912 ≤ i)] at u
  by_cases h936 : i < 960
  · have u := forall_ok block936 (i-936) (by omega)
    change sample (936+(i-936)) = true at u
    rwa [Nat.add_sub_of_le (by omega : 936 ≤ i)] at u
  by_cases h960 : i < 984
  · have u := forall_ok block960 (i-960) (by omega)
    change sample (960+(i-960)) = true at u
    rwa [Nat.add_sub_of_le (by omega : 960 ≤ i)] at u
  by_cases h984 : i < 1008
  · have u := forall_ok block984 (i-984) (by omega)
    change sample (984+(i-984)) = true at u
    rwa [Nat.add_sub_of_le (by omega : 984 ≤ i)] at u
  by_cases h1008 : i < 1032
  · have u := forall_ok block1008 (i-1008) (by omega)
    change sample (1008+(i-1008)) = true at u
    rwa [Nat.add_sub_of_le (by omega : 1008 ≤ i)] at u
  by_cases h1032 : i < 1056
  · have u := forall_ok block1032 (i-1032) (by omega)
    change sample (1032+(i-1032)) = true at u
    rwa [Nat.add_sub_of_le (by omega : 1032 ≤ i)] at u
  by_cases h1056 : i < 1080
  · have u := forall_ok block1056 (i-1056) (by omega)
    change sample (1056+(i-1056)) = true at u
    rwa [Nat.add_sub_of_le (by omega : 1056 ≤ i)] at u
  by_cases h1080 : i < 1104
  · have u := forall_ok block1080 (i-1080) (by omega)
    change sample (1080+(i-1080)) = true at u
    rwa [Nat.add_sub_of_le (by omega : 1080 ≤ i)] at u
  by_cases h1104 : i < 1128
  · have u := forall_ok block1104 (i-1104) (by omega)
    change sample (1104+(i-1104)) = true at u
    rwa [Nat.add_sub_of_le (by omega : 1104 ≤ i)] at u
  by_cases h1128 : i < 1149
  · have u := forall_ok block1128 (i-1128) (by omega)
    change sample (1128+(i-1128)) = true at u
    rwa [Nat.add_sub_of_le (by omega : 1128 ≤ i)] at u

  omega

theorem shared : SharedRadial := shared_of_rows fun i h => sample_sound h (allsamples i h)
end T31.One.Lane
