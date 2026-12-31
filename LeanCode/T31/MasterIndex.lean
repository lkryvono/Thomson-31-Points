module
public import T31.Production
public import T31.Certificates.Section.Section0
public import T31.Certificates.Section.Section16
public import T31.Certificates.Section.Section32
public import T31.Certificates.Section.Section48
public import T31.Certificates.Section.Section64
public import T31.Certificates.Section.Section80
public import T31.Certificates.Section.Section96
public import T31.Certificates.Section.Section112
public import T31.Certificates.Section.Section128
public import T31.Certificates.Section.Section144
public import T31.Certificates.Section.Section160
public import T31.Certificates.Section.Section176
public import T31.Certificates.Section.Section192
public import T31.Certificates.Section.Section208
public import T31.Certificates.Section.Section224
public import T31.Certificates.Section.Section240
public import T31.Certificates.Section.Section256
public import T31.Certificates.Section.Section272
public import T31.Certificates.Section.Section288
public import T31.Certificates.Section.Section304
public import T31.Certificates.Section.Section320
public import T31.Certificates.Section.Section336
public import T31.Certificates.Section.Section352
public import T31.Certificates.Section.Section368
public import T31.Certificates.Section.Section384
public import T31.Certificates.Section.Section400
public import T31.Certificates.Section.Section416
public import T31.Certificates.Section.Section432
public import T31.Certificates.Section.Section448
set_option maxHeartbeats 0
namespace T31.Labels.Shelf
public theorem enumeration : Covers ProductionBook 0 45132 := (union 224 22400 rfl (union 112 11200 rfl (union 48 4800 rfl (union 16 1600 rfl full0 (union 32 3200 rfl full16 full32)) (union 80 8000 rfl (union 64 6400 rfl full48 full64) (union 96 9600 rfl full80 full96))) (union 160 16000 rfl (union 128 12800 rfl full112 (union 144 14400 rfl full128 full144)) (union 192 19200 rfl (union 176 17600 rfl full160 full176) (union 208 20800 rfl full192 full208)))) (union 336 33600 rfl (union 272 27200 rfl (union 240 24000 rfl full224 (union 256 25600 rfl full240 full256)) (union 304 30400 rfl (union 288 28800 rfl full272 full288) (union 320 32000 rfl full304 full320))) (union 400 40000 rfl (union 368 36800 rfl (union 352 35200 rfl full336 full352) (union 384 38400 rfl full368 full384)) (union 432 43200 rfl (union 416 41600 rfl full400 full416) (union 448 44800 rfl full432 full448)))))
public theorem member {i : Nat} (h : i < 45132) :
    nameAt ProductionBook i ∈ ProductionBook.words := coveredMem ProductionGood enumeration h
public theorem rowChecked {i : Nat} (h : i < 45132) :
    ∃ c : Plain.Cert, c.code = nameAt ProductionBook i ∧ Plain.quick edge1Plain c = true :=
  ProductionGood.2 _ (member h)
end T31.Labels.Shelf
