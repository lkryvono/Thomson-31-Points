module
public import T31.GeoCurve10
public import T31.NodeRange9
public import T31.NodeDigits10
@[expose] public section
/-! # Lower bounds of the angles and bounds of `D` at the nodes
Cosines are integers over `U = 2*10^22`; angles and `D` are integers over `2^34`. `cos` is replaced by its Taylor
polynomial of degree 18, evaluated exactly (`KC9 = 18! * 2^612`). -/
namespace T31.Node
open T31.One Lane Lane.Form Cert T31.Face CaseGeometry
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 8192
set_option linter.all false
set_option exponentiation.threshold 1000

def KC1 : ℕ := 90315258984881964711936
def KC2 : ℕ := 6397526278828472513728059179465998707028131840
def KC3 : ℕ := 343655399273747275873854538931189866213119471858244986561040251617280
def KC4 : ℕ := 13388650598297118797933775723708407599905204057960854584422547169493408359641498370451701760
def KC5 : ℕ := 355646895953911514995453703235428027759364021758415880930580230312608216732099460232976895857781017763811583590400
def KC6 : ℕ := 5878232434162829216141852927184698511014921071256186308015793173144455861487286969061649426846781073048493938648799657739137512269414400
def KC7 : ℕ := 52048439673014612103676709034829201374755833749466222314334254360934096192909025433286604432948707772558636591580452945039195586334481659515760327148961792000
def KC8 : ℕ := 184343855248130190402462417313182353177150493726640670751937314576765421792533554834469883002425416585537263520479049558055005116685032913886064929847440916917125119021284327424000
def KC9 : ℕ := 108817405418342944464958910040180929818324112191374794959775355555835043348845044780230131550048550912368553587992870051676742200072202208303034281888559607654810929842187651009030655707877514149888000
def KCC : ℕ := 11841227721980012408482703228013563773301987646651788284355174994317931597812200885379143454062243969077573421861166355458130207869336854555742575068023092113632148751466499609811949434606989202177772059326996978758480194726263417767950267513276303931673365009537017790952862248691400166545990255187493763780186454557863538801993960235515794596510500725377469645093992357088672304885659330412544000000

def UU : ℝ := 20000000000000000000000
def U4 : ℕ := 160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
/-- `KC9 cos(θ) = KC9 - V * cosH V` with `V = θ^2` -/
def cosH (V : ℕ) : ℕ :=
  Nat.sub KC8 (Nat.mul V (Nat.sub KC7 (Nat.mul V (Nat.sub KC6 (Nat.mul V (Nat.sub KC5 (Nat.mul V
    (Nat.sub KC4 (Nat.mul V (Nat.sub KC3 (Nat.mul V (Nat.sub KC2 (Nat.mul V (Nat.sub KC1 V))))))))))))))

theorem cos_cast {V : ℕ} (h : V ≤ 9*2^68) : ((cosH V : ℕ):ℝ) =
    KC8 - V*(KC7 - V*(KC6 - V*(KC5 - V*(KC4 - V*(KC3 - V*(KC2 - V*(KC1 - V))))))) := by
  have st {A K K' : ℕ} (a : A ≤ K) (b : 9*2^68*K ≤ K') : V*A ≤ K' := (Nat.mul_le_mul h a).trans b
  have h1 : V ≤ KC1 := h.trans (by unfold KC1;norm_num)
  have h2 : V*(KC1-V) ≤ KC2 := st (Nat.sub_le ..) (by unfold KC1 KC2;norm_num)
  have h3 : V*(KC2-V*(KC1-V)) ≤ KC3 := st (Nat.sub_le ..) (by unfold KC2 KC3;norm_num)
  have h4 : V*(KC3-V*(KC2-V*(KC1-V))) ≤ KC4 := st (Nat.sub_le ..) (by unfold KC3 KC4;norm_num)
  have h5 : V*(KC4-V*(KC3-V*(KC2-V*(KC1-V)))) ≤ KC5 := st (Nat.sub_le ..) (by unfold KC4 KC5;norm_num)
  have h6 : V*(KC5-V*(KC4-V*(KC3-V*(KC2-V*(KC1-V))))) ≤ KC6 := st (Nat.sub_le ..) (by unfold KC5 KC6;norm_num)
  have h7 : V*(KC6-V*(KC5-V*(KC4-V*(KC3-V*(KC2-V*(KC1-V)))))) ≤ KC7 := st (Nat.sub_le ..) (by unfold KC6 KC7;norm_num)
  have h8 : V*(KC7-V*(KC6-V*(KC5-V*(KC4-V*(KC3-V*(KC2-V*(KC1-V))))))) ≤ KC8 :=
    st (Nat.sub_le ..) (by unfold KC7 KC8;norm_num)
  change ((KC8-V*(KC7-V*(KC6-V*(KC5-V*(KC4-V*(KC3-V*(KC2-V*(KC1-V))))))) : ℕ):ℝ) = _
  rw [Nat.cast_sub h8,Nat.cast_mul,Nat.cast_sub h7,Nat.cast_mul,Nat.cast_sub h6,Nat.cast_mul,Nat.cast_sub h5,
    Nat.cast_mul,Nat.cast_sub h4,Nat.cast_mul,Nat.cast_sub h3,Nat.cast_mul,Nat.cast_sub h2,Nat.cast_mul,Nat.cast_sub h1]

theorem cos_int {θ : ℕ} (h : θ*θ ≤ 9*2^68) :
    cosT 10 ((θ:ℝ)/2^34) * KC9 = KC9 - ((θ*θ : ℕ):ℝ)*(cosH (θ*θ) : ℕ) := by
  rw [cos_cast h]
  push_cast
  unfold KC1 KC2 KC3 KC4 KC5 KC6 KC7 KC8 KC9
  simp only [cosT,Finset.sum_range_succ,Finset.sum_range_zero]
  norm_num [Nat.factorial]
  ring

theorem cos_lower10 {t : ℝ} (ht : 0 ≤ t) : cosT 10 t ≤ Real.cos t := by
  have := (taylor 9).1 t ht; norm_num at this; linarith

end
end T31.Node
