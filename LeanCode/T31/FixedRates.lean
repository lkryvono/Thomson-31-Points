module
public import T31.StmtNotes
public import T31.ConcreteHue
public import T31.Certificates.RateG.RateG0
public import T31.Certificates.RateG.RateG1
public import T31.Certificates.RateG.RateG2
public import T31.Certificates.RateG.RateG3
public import T31.Certificates.RateG.RateG4
public import T31.Certificates.RateG.RateG5
public import T31.Certificates.RateG.RateG6
public import T31.Certificates.RateG.RateG7
public import T31.Certificates.RateG.RateG8
@[expose] public section
noncomputable section
namespace G16.Bridge
open T31 T31.Words T31.Slip T31.Face T31.CaseGeometry T31.Assembly T31.Rims T31.Census
open Production Receipt31 Finset
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 22000
open Markets Card Orbit

theorem ratePrice (t : Outer.Table) (r : Outer.Radius) (h : r.n=2240000000) :
    t.p = (t.c r).price := by
  have l : r.len = 0.224 := by norm_num [Outer.Radius.len,h,P16.S]
  rw [Outer.Table.c,l]
  rfl

def family0 : Scheme := ⟨hue4,rates0,bin4,four⟩
theorem sound0 : family0.Sound := ⟨fourLaws,rates0law,bin4_lt⟩

def family1 : Scheme := ⟨hue4,rates1,bin4,four⟩
theorem sound1 : family1.Sound := ⟨fourLaws,rates1law,bin4_lt⟩

def family2 : Scheme := ⟨hue4,rates2,bin4,four⟩
theorem sound2 : family2.Sound := ⟨fourLaws,rates2law,bin4_lt⟩

def family3 : Scheme := ⟨hue4,rates3,bin4,four⟩
theorem sound3 : family3.Sound := ⟨fourLaws,rates3law,bin4_lt⟩

def family4 : Scheme := ⟨hue4,rates4,bin4,four⟩
theorem sound4 : family4.Sound := ⟨fourLaws,rates4law,bin4_lt⟩

def family5 : Scheme := ⟨hue4,rates5,bin4,four⟩
theorem sound5 : family5.Sound := ⟨fourLaws,rates5law,bin4_lt⟩

def family6 : Scheme := ⟨hue4,rates6,bin4,four⟩
theorem sound6 : family6.Sound := ⟨fourLaws,rates6law,bin4_lt⟩

def family7 : Scheme := ⟨hue4,rates7,bin4,four⟩
theorem sound7 : family7.Sound := ⟨fourLaws,rates7law,bin4_lt⟩

def family8 : Scheme := ⟨hue4,rates8,bin4,four⟩
theorem sound8 : family8.Sound := ⟨fourLaws,rates8law4,bin4_lt⟩

def family9 : Scheme := ⟨hue5,rates8,bin5,five⟩
theorem sound9 : family9.Sound := ⟨fiveLaws,rates8law5,fun x => lt_trans (bin5_lt x) (by decide : 32<48)⟩

end G16.Bridge
end
