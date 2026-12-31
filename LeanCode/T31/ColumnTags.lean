module
public import T31.ColumnCuts

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T31.One.Lane
open Cert Finset
noncomputable section

theorem decodeTag {m a b c : ℕ} (u : a ≤ 255) (v : b ≤ 255) (w : c ≤ 255)
    (t : m < 2^107)
    (e : (m + (a*2^120 + b*2^132 + c*2^144)) &&& tagMask = totalTag) :
    a = 1 ∧ b = 1 ∧ c = 1 := by
  have eq := congrArg (· >>> 120) e
  rw [Nat.shiftRight_and_distrib,show tagMask >>> 120 = 2^48-1 by decide,
      Nat.and_two_pow_sub_one_eq_mod,show totalTag >>> 120 = 1+2^12+2^24 by decide,
      Nat.shiftRight_eq_div_pow] at eq
  omega

theorem key_readout {x n : ℕ} {f : ℕ → ℕ} (t : Sized n 104 x)
    (ok : (pack 168 n f &&& bits (rep 168 n) 104) =
      bits (rep 168 n &&& ((pack 168 n f) >>> 36)) 168 &&& x) :
    pack 168 n (laneKey (pack 168 n f)) = pack 168 n (filtered (pack 168 n f) (read168 x)) := by
  rw [take_k (by decide : 104≤168)] at ok
  have rhs := filter_pack (x:=pack 168 n f) (fits_to t.2 (by decide : 104≤168))
  rw [pack_get t.1] at rhs
  exact ok.trans rhs

theorem geo_head {x y n : ℕ} (t : Sized n 104 y)
    (ok : (x &&& bits (rep 168 n) 104) = bits (rep 168 n &&& (x >>> 36)) 168 &&& y)
    {r : ℕ} (b : r<n) (a : onN x r = true) :
    laneKey x r = read168 y r := by
  rw [take_k (by decide : 104≤168)] at ok
  have rhs := filter_pack (x:=x) (fits_to t.2 (by decide : 104≤168))
  rw [pack_get t.1] at rhs
  have e := congrArg (fun z => get 168 z r) (ok.trans rhs)
  rw [get_pack (show Fits 168 n (fun i => atN (read168 x i) 104 0) from
    fun i _ => lt_trans (fetch_lt ..) (by decide : (2:ℕ)^104 < 2^168)) _ b,
    get_pack (fit_filter (fits_to t.2 (by decide : 104≤168))) _ b,filtered,if_pos a] at e
  exact e

theorem match_counts {v : VP} {g : QBGrid} {x : ℕ} (a : GeoColumns g) (b : RowsOK v)
    (ok : (pack 168 g.g.n (filtered x (rowSum g v)) &&& (bits (rep 168 g.g.n) 48 <<< 120)) =
       (rep 168 g.g.n &&& (x >>> 36))*totalTag) {r : ℕ} (p : r<g.g.n) (k : onN x r = true) :
    (nodesOn g v r 0).card = 1 ∧ (nodesOn g v r 1).card = 1 ∧
      (nodesOn g v r 2).card = 1 := by
  rw [Nat.shiftLeft_eq,word_mask (by decide : 0<168),pack_mul,take_tag] at ok
  have e := congrArg (fun z => get 168 z r) ok
  have t : Fits 168 g.g.n (fun _ => totalTag) := fun _ _ => by dsimp only;decide
  have s : Fits 168 g.g.n (fun _ => (2^48-1)*2^120) := fun _ _ => by dsimp only;decide
  rw [get_and,get_pack (fit_filter (fit_sum a b)) r p,get_pack s r p,get_pack (fit_filter t) r p,
    filtered,filtered,if_pos k,if_pos k] at e
  exact decodeTag (nodes_card g b r 0) (nodes_card g b r 1) (nodes_card g b r 2) (small_money a b p) e

end
end T31.One.Lane
