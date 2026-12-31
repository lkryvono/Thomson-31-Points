module
public import T31.R5.Meta
public import T31.Ball.Slot

@[expose] public section
namespace T31.Ball.Cert
set_option maxHeartbeats 1400000
noncomputable section

def Table.radius (T : Table) : ℝ := T.V / 2^85
def Table.gamma (T : Table) : ℝ := T.g / 1073741824

theorem side_data {V g b S : ℕ} {d : Side} {neg : Bool} (hd : sideOK V g b S d neg = true)
    {r s L : ℝ} (hs : 0 < s) (h1 : (S : ℝ) ≤ 2^30*s) (h2 : 2^30*s < S+2)
    (ha : (d.a : ℝ) ≤ 2^30*r) (hL : 0 ≤ L) (hp : (r^2-s^2)^2 ≤ 4*(8-s^2-r^2)*L) :
    d.F / (2:ℝ)^25 * (r-s)^2 ≤ L := by
  simp only [sideOK,Bool.and_eq_true,decide_eq_true_eq] at hd
  obtain ⟨⟨⟨_,hc⟩,he⟩,_⟩ := hd
  have hc' : ((S:ℝ)+2)^2+d.a^2 < 8*2^60 := by exact_mod_cast hc
  have he' : (16:ℝ)*2^60*d.F ≤ 2^24*((S:ℝ)+d.a)^2+2*((S:ℝ)^2+d.a^2)*d.F := by exact_mod_cast he
  have hu := pow_le_pow_left₀ (by positivity) h2.le 2
  have hl := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
  have hl' := mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg d.F : (0:ℝ) ≤ _)
  have ht := pow_le_pow_left₀ (show (0:ℝ) ≤ S+d.a by positivity)
    (add_le_add_left h1 (d.a:ℝ)) 2
  apply Bern.sharp (a := d.a / (2:ℝ)^30) (by positivity) hs (by linarith only [ha]) _ _ hL hp
  · linarith only [hc',hu]
  · linarith only [he',hl',ht]

theorem square_cut {u m F V : ℝ} (hF : 0 ≤ F) (hu : 0 ≤ u) (hm : 0 ≤ m)
    (hv : (16777216+F)*u^2 ≤ V) (hb : V ≤ (16777216+F)*m^2) : u ≤ m := by
  by_contra! e
  have t := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ e hm (show 2 ≠ 0 by decide))
    (show 0 < 16777216+F by positivity)
  exact (hv.trans hb).not_gt t

theorem row_data {T : Table} {D : Dat} {k : ℕ} (ok : rowOK T D k = true)
    {s r q L : ℝ} (hs1 : ((T.row k).S : ℝ) ≤ 2^30*s) (hs2 : 2^30*s < (T.row k).S+2)
    (lo : (T.row k).lo / (10:ℝ)^11 ≤ r) (hi : r ≤ (T.row k).hi / (10:ℝ)^11)
    (hq : (r-s)^2 ≤ q) (hL : 0 ≤ L) (hR : L+q/2 ≤ T.radius)
    (hp : (r^2-s^2)^2 ≤ 4*(8-s^2-r^2)*L) :
    0 < s ∧ (T.row k).S ≤ 2^31 ∧ ∃ (d : Side) (neg : Bool),
      sideOK T.V T.g (CAP.slot 484 D.b k) (T.row k).S d neg = true ∧
      (if neg then -(d.m:ℝ) else 0) ≤ 2^30*(r-s) ∧
      2^30*(r-s) < (if neg then 0 else (d.m:ℝ)) ∧ d.F / (2:ℝ)^25 * (r-s)^2 ≤ L := by
  simp only [rowOK,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨h0,hS⟩,ha⟩,hl⟩,hu⟩,hh⟩,cl⟩,cu⟩ := ok
  have hs : 0 < s := by linarith only [hs1, (Nat.cast_pos.mpr h0 : (0:ℝ) < (T.row k).S)]
  refine ⟨hs,hS,?_⟩
  let S := (T.row k).S
  let l := (T.row k).left
  let u := (T.row k).right
  unfold Table.radius at hR
  rcases lt_or_ge r s with h|h
  · have ar : (l.a:ℝ) ≤ 2^30*r := by
      rcases ha with a|⟨a,b⟩
      · have ae : (l.a:ℝ)*10^11 ≤ (T.row k).lo*(2:ℝ)^30 := by exact_mod_cast a
        linarith only [ae,lo]
      have be : (T.V:ℝ) ≤ 2^24*((S-l.a:ℕ):ℝ)^2 := by exact_mod_cast b
      rw [Nat.cast_sub a] at be
      have t := square_cut (F := 0) (V := T.V) (by norm_num)
        (show 0 ≤ 2^30*(s-r) by linarith only [h]) (sub_nonneg.mpr (Nat.cast_le.mpr a : (l.a:ℝ) ≤ S))
        (by linarith only [hq,hL,hR]) (by linarith only [be])
      linarith only [t,hs1]
    have e := side_data cl hs hs1 hs2 ar hL hp
    refine ⟨l,true,cl,?_,by change 2^30*(r-s) < 0; linarith only [h],e⟩
    change -(l.m:ℝ) ≤ _
    rcases hl with p|p
    · have p' : ((S:ℝ)+2)*10^11 ≤ (T.row k).lo*(2:ℝ)^30+l.m*(10:ℝ)^11 := by exact_mod_cast p
      linarith only [p',hs2,lo]
    have p' : (T.V:ℝ) ≤ (16777216+(l.F:ℝ))*l.m^2 := by exact_mod_cast p
    have t := square_cut (Nat.cast_nonneg _) (show 0 ≤ 2^30*(s-r) by linarith only [h])
      (Nat.cast_nonneg _) (by linarith only [e,hq,hR]) p'
    linarith only [t]
  have ar : (u.a:ℝ) ≤ 2^30*r := le_trans (Nat.cast_le.mpr hu) (by linarith only [hs1,h])
  have e := side_data cu hs hs1 hs2 ar hL hp
  refine ⟨u,false,cu,by change 0 ≤ 2^30*(r-s); linarith only [h],?_,e⟩
  change _ < (u.m:ℝ)
  rcases hh with p|p
  · have p' : (T.row k).hi*(2:ℝ)^30 < ((S:ℝ)+u.m)*10^11 := by exact_mod_cast p
    linarith only [p',hs1,hi]
  have p' : (T.V:ℝ) < (16777216+(u.F:ℝ))*u.m^2 := by exact_mod_cast p
  by_contra! hn
  have t := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hn 2)
    (show 0 ≤ 16777216+(u.F:ℝ) by positivity)
  linarith only [t,p',e,hq,hR]
end
end T31.Ball.Cert
