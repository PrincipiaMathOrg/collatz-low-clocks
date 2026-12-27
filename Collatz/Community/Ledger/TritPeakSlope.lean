import Collatz.Community.Ledger.SparseTritDeficit
import Collatz.Community.Ledger.OddTableSquare
import Collatz.Community.Ledger.TritCollision

/-
Prepared for the Principia Collatz project by Fabian Franz with OpenAI ChatGPT.
SPDX-License-Identifier: Apache-2.0

Uses Collatz from the low clocks (Hou, Kolpakov, Kudeba, Shakov,
Ullrich and contributors), the project's port of Lech Mazur's work,
and community modules by jtsonis, uimspeedrun and fabianfranz.
See the upstream NOTICE and CITATION.cff. Adaptations are identified
below. No assertion of either open Collatz step.
-/

/-!
# Growth of the upper tail of one odd trit table

For y>0 put l(y) = 1+floor(log_3 y). Use the community Syracuse table
h_k, with the full-period normalization. Put

    P(k) = sum_{y odd, 0<y<3^k} max(h_k(y)-l(y)^4,0)/y.

* peak_increment. P(k+1)-P(k) converges to the same netLimit as in
  IntegerTritTrace and RayAccounting. This is a one-depth increment,
  before Cesaro averaging.
* peak_rate. netLimit is between c lambda e and lambda e for an
  absolute c>0, where lambda=log(4/3)/2 and e is the natural density
  of unbounded trajectories.
* peak_growth_iff. Every trajectory is bounded iff for every eps>0
  there are arbitrarily large k with P(k+1) <= P(k)+eps.
  No assumption on further cycles is needed.

For a general admissible threshold the clipped observable differs by
a convergent correction from the signed excess in OddTableSquare.
Use SparseTritDeficit for negative displacements and off the sparse
set. On it, the threshold itself is summable. TritCollision gives
a summable upper bound for the baseline above the threshold.

The upper estimate in the criterion is still open.
-/

namespace CollatzConjecture.Ceiling.TritPeakSlope
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritCollision SparseTritDeficit
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open TritBandScreen (bandScale band_scale_grows)
open InwardBalance (max_before escapeRate escape_law free_total)
open SquareRootClock (DepthBound)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

theorem net_sandwich :
    ∃ c : ℝ, 0 < c ∧ c*(∑' x, freeSupply x) ≤ netLimit ∧ netLimit ≤ ∑' x, freeSupply x := by
  obtain ⟨c,l,h⟩ := keptH_floor
  refine ⟨c,l,?_,?_⟩
  · have g := balance_positive (fun x => sub_nonneg.mpr (h x)) (kept_balance.sub (free_balance.smul c))
      (keptTrit_summable.sub (freeSupply_sum.mul_left c)) (fun x => by
        simpa using (kept_fade x).sub ((free_fade x).const_mul c))
    rw [keptTrit_summable.tsum_sub (freeSupply_sum.mul_left c),tsum_mul_left] at g
    exact sub_nonneg.mp g
  have g := balance_positive (fun x => sub_nonneg.mpr (keptH_le x))
    (free_balance.sub kept_balance) (freeSupply_sum.sub keptTrit_summable)
    (fun x => by simpa using (free_fade x).sub (kept_fade x))
  rw [freeSupply_sum.tsum_sub keptTrit_summable] at g
  exact sub_nonneg.mp g

end CollatzConjecture.Ceiling.TritPeakSlope

namespace CollatzConjecture.Ceiling.TritPeakSlope
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritCollision SparseTritDeficit
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open TritBandScreen (bandScale band_scale_grows)
open InwardBalance (max_before escapeRate escape_law free_total)
open SquareRootClock (DepthBound)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

theorem escapeRate_pos (p : ¬Bounded x) : 0 < escapeRate := by
  obtain ⟨y,l,u,r⟩ := some_unit (escaping_pos p)
  obtain ⟨b,h⟩ := density_list
  have m (z : ℕ) (g : reachesTarget y z) : ¬Bounded z :=
    mt (ancestor_bounded g).mp (escaping_later p r)
  exact (CertifiedTargetMargin.unit_anchor h l u).trans_le (le_of_tendsto_of_tendsto' (h y) escape_law
    (positiveStartsFraction_mono m))

end CollatzConjecture.Ceiling.TritPeakSlope

namespace CollatzConjecture.Ceiling.TritPeakSlope
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritCollision SparseTritDeficit
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open TritBandScreen (bandScale band_scale_grows)
open InwardBalance (max_before escapeRate escape_law free_total)
open SquareRootClock (DepthBound)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

theorem net_rate : ∃ c : ℝ, 0 < c ∧
    c*(scale*escapeRate) ≤ netLimit ∧ netLimit ≤ scale*escapeRate := by
  rw [← free_total]
  exact net_sandwich

theorem net_pos (p : ¬Bounded x) : 0 < netLimit := by
  obtain ⟨_,l,h,_⟩ := net_rate
  exact (mul_pos l (mul_pos scale_pos (escapeRate_pos p))).trans_le h

theorem net_zero (q : NoDivergentOrbit) : netLimit = 0 := by
  unfold netLimit
  rw [← tsum_zero (α:=ℝ) (β:=ℕ)]
  refine tsum_congr fun x => ?_
  rcases Nat.eq_zero_or_pos x with rfl|u
  · have g : ¬High 0 := fun t => (high_pos t).false
    rw [keptTrit,newTrit_off g,mul_zero]
  rw [keptTrit,bounded_discount (q x u) u,zero_mul]

end CollatzConjecture.Ceiling.TritPeakSlope

namespace CollatzConjecture.Ceiling.TritPeakSlope
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritCollision SparseTritDeficit
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open TritBandScreen (bandScale band_scale_grows)
open InwardBalance (max_before escapeRate escape_law free_total)
open SquareRootClock (DepthBound)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

noncomputable def swellSigned (k : ℕ) := oddReading k (fun _ => 1)

noncomputable def swellEdge (k x : ℕ) :=
  if kk x ≤ k then rowPath x (k-kk x)*newTrit 0 x else 0

lemma swell_single (k x : ℕ) :
    (pulseLine (k+1) x (fun _ => 1) - pulseLine k x (fun _ => 1))*newTrit 0 x = swellEdge k x := by
  rw [line_weight,line_weight,swellEdge]
  simp only [mul_one]
  split
  · rename_i h
    rw [show k+1-kk x = k-kk x+1 by omega,sum_range_succ,add_sub_cancel_left]
  rename_i h
  simp [Nat.sub_eq_zero_of_le (by omega : k+1 ≤ kk x),Nat.sub_eq_zero_of_le (by omega : k ≤ kk x)]

lemma swell_line_sum (k : ℕ) :
    Summable (fun x => pulseLine k x (fun _ => 1)*newTrit 0 x) := by
  apply summable_of_ne_finset_zero (s:=range (3^k))
  intro x hx
  rw [line_off (le_of_not_gt (mt mem_range.mpr hx)),zero_mul]

lemma swell_edge_sum (k : ℕ) :
    swellSigned (k+1) - swellSigned k = ∑' x, swellEdge k x := by
  rw [swellSigned,swellSigned,pulse_transport,pulse_transport,
    ← (swell_line_sum (k+1)).tsum_sub (swell_line_sum k)]
  refine tsum_congr fun x => ?_
  rw [← sub_mul,swell_single]

lemma swell_edge_bound (k x : ℕ) :
    ‖swellEdge k x‖ ≤ ‖newTrit 0 x‖ := by
  unfold swellEdge
  split
  · rw [norm_mul,Real.norm_eq_abs,rowPath,abs_of_pos (odd_discount_range ..).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (odd_discount_range ..).2
  rw [norm_zero]
  exact norm_nonneg _

theorem swell_increment :
    Tendsto (fun k => swellSigned (k+1)-swellSigned k) atTop (𝓝 netLimit) := by
  simp_rw [swell_edge_sum]
  refine tendsto_tsum_of_dominated_convergence newTrit_first.norm ?_
    (Eventually.of_forall swell_edge_bound)
  intro x
  have t : Tendsto (fun k : ℕ => k - kk x) atTop atTop := by
    refine tendsto_atTop.2 fun i => ?_
    filter_upwards [eventually_ge_atTop (i+kk x)] with j h
    omega
  refine (((weight_path_limit x).comp t).mul_const (newTrit 0 x)).congr' ?_
  filter_upwards [eventually_ge_atTop (kk x)] with k h
  exact (ite_eq_left h).symm

end CollatzConjecture.Ceiling.TritPeakSlope

namespace CollatzConjecture.Ceiling.TritPeakSlope
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritCollision SparseTritDeficit
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open TritBandScreen (bandScale band_scale_grows)
open InwardBalance (max_before escapeRate escape_law free_total)
open SquareRootClock (DepthBound)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

noncomputable def swellCut (y : ℕ) := (kk y:ℝ)^4 / y

noncomputable def swellLeak (y : ℕ) := max (TaoDensity.H y - swellCut y) 0

lemma swell_cut_nn (y : ℕ) : 0 ≤ swellCut y := by unfold swellCut;positivity

lemma swell_leak_nn (y : ℕ) : 0 ≤ swellLeak y := le_max_right ..

lemma swell_leak_cell (l : 3^j ≤ y) (r : y < 3^(j+1)) :
    swellLeak y ≤ h (j+1) y ^ 2 / (((j+1:ℕ):ℝ)^4*3^j) := by
  have e : kk y = j+1 := congrArg (· + 1) (shell_kk l r)
  have f : (3:ℝ)^j ≤ y := by exact_mod_cast l
  have g : 0 < (y:ℝ) := lt_of_lt_of_le (by positivity) f
  rw [swellLeak,swellCut,TaoDensity.H,e,← sub_div]
  refine max_le ?_ (by positivity)
  have h : h (j+1) y - ((j+1:ℕ):ℝ)^4 ≤ h (j+1) y ^ 2 / ((j+1:ℕ):ℝ)^4 := by
    refine (le_div_iff₀ (by positivity)).mpr ?_
    nlinarith only [sq_nonneg (h (j+1) y - ((j+1:ℕ):ℝ)^4),
      sq_nonneg (h (j+1) y),sq_nonneg (((j+1:ℕ):ℝ)^4)]
  rw [← div_div]
  exact div_le_div₀ (by positivity) h (by positivity) f

lemma swell_leak_band (j : ℕ) :
    ∑ y ∈ Ico (3^j) (3^(j+1)), swellLeak y ≤ 27 * (1/((j+1:ℕ):ℝ)^2) := by
  have v : Ico (3^j) (3^(j+1)) ⊆ range (3^(j+1)) :=
    fun _ h => mem_range.mpr (mem_Ico.mp h).2
  refine (sum_le_sum (fun y hy =>
    swell_leak_cell (mem_Ico.mp hy).1 (mem_Ico.mp hy).2)).trans ?_
  rw [← sum_div]
  refine (div_le_div_of_nonneg_right
    (sum_le_sum_of_subset_of_nonneg v (fun _ _ _ => sq_nonneg _)) (by positivity)).trans ?_
  have h := trit_energy_bound (j+1)
  unfold tritEnergy at h
  have z : (2*((j+1:ℕ):ℝ)+1)*(((j+1:ℕ):ℝ)+2) ≤ 9*((j+1:ℕ):ℝ)^2 := by
    push_cast
    nlinarith
  refine (div_le_iff₀ (by positivity)).mpr ?_
  exact ((div_le_iff₀ (by positivity)).mp (h.trans z)).trans_eq (by
    rw [pow_succ (3:ℝ) j];field_simp;ring)

theorem swell_leak_sum : Summable swellLeak := by
  have h : Summable (fun j : ℕ => 1/(j:ℝ)^2) := Real.summable_one_div_nat_pow.mpr (by decide)
  refine reef_shells swell_leak_nn ?_
  exact Summable.of_nonneg_of_le (fun n => sum_nonneg fun y _ => swell_leak_nn y)
    swell_leak_band (((summable_nat_add_iff 1).mpr h).mul_left 27)

end CollatzConjecture.Ceiling.TritPeakSlope

namespace CollatzConjecture.Ceiling.TritPeakSlope
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritCollision SparseTritDeficit
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open TritBandScreen (bandScale band_scale_grows)
open InwardBalance (max_before escapeRate escape_law free_total)
open SquareRootClock (DepthBound)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

noncomputable def swellZone (y : ℕ) := if reefZone y then swellCut y else 0
noncomputable def swellConst : ℝ := 2*1701*181*524272^2*21^4*2^21

lemma swell_zone_nn (y : ℕ) : 0 ≤ swellZone y := by
  unfold swellZone
  split
  · exact swell_cut_nn y
  exact le_rfl

lemma swell_zone_band (j : ℕ) :
    ∑ y ∈ Ico (3^j) (3^(j+1)), swellZone y ≤
      swellConst * (bandScale j:ℝ)^6 * (1/2)^bandScale j := by
  let m := bandScale j
  let S := (Ico (3^j) (3^(j+1))).filter reefZone
  have hm : 1 ≤ m := by unfold m bandScale;omega
  have u : S ⊆ range (2^(20*(m+1))) := fun _ h => mem_range.mpr
    ((mem_Ico.mp (mem_filter.mp h).1).2.trans_le (reef_band j).2)
  have hc : (S.card:ℝ) ≤ 2*(1701*(1+20*((m:ℝ)+1+1)^2)*524272^(m+1+1)) := by
    have hh := reef_zone_size u (fun _ hx => (mem_filter.mp hx).2)
    exact_mod_cast hh
  have hv : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hx : (j:ℝ)+1 ≤ 21*(m:ℝ) := by
    have ht : (j:ℝ) ≤ 20*m := by exact_mod_cast (reef_band j).1
    linarith
  have hw : (S.card:ℝ) ≤ 2*(1701*(181*(m:ℝ)^2)*(524288^m*524272^2)) := by
    rw [show m+1+1 = m+2 from rfl,pow_add] at hc
    exact hc.trans (by gcongr <;> first | norm_num1; done | nlinarith)
  simp only [swellZone,← sum_filter]
  have h (y) (hy : y ∈ S) : swellCut y ≤ (21*(m:ℝ))^4/3^j := by
    obtain ⟨hl,hu⟩ := mem_Ico.mp (mem_filter.mp hy).1
    rw [swellCut,kk,shell_kk hl hu,Nat.cast_succ]
    exact div_le_div₀ (by positivity) (pow_le_pow_left₀ (by positivity) hx 4)
      (by positivity) (by exact_mod_cast hl)
  refine (sum_le_sum h).trans ?_
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc,div_le_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_right hw (by positivity)).trans ?_
  have hi : (524288:ℝ)^m = (1/2)^m * 2^(20*m) := by
    rw [pow_mul,← mul_pow];norm_num
  rw [hi]
  refine le_trans (b:=(2:ℝ)*(1701*(181*(m:ℝ)^2)*(((1/2)^m*(2^21*3^j))*524272^2)) *
    (21*(m:ℝ))^4) ?_ ?_
  · have hb : (2:ℝ)^(20*m) ≤ 2^21*3^j := max_before j
    gcongr
  exact le_of_eq (by unfold swellConst m;ring)

theorem swell_zone_sum : Summable swellZone := by
  refine reef_shells swell_zone_nn (reef_square_test
    (fun j => sum_nonneg fun x _ => swell_zone_nn x) ?_)
  have hf := (tendsto_pow_const_mul_const_pow_of_lt_one 8
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).comp band_scale_grows
  have hg := hf.const_mul (400*swellConst)
  rw [mul_zero] at hg
  refine squeeze_zero (fun j => mul_nonneg (sq_nonneg _)
    (sum_nonneg fun y _ => swell_zone_nn y)) (fun j => ?_) hg
  have f : (j:ℝ) ≤ 20*bandScale j := by exact_mod_cast (reef_band j).1
  refine (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) f 2) (swell_zone_band j)
    (sum_nonneg fun y _ => swell_zone_nn y) (by positivity)).trans_eq ?_
  simp only [Function.comp_apply]
  ring

end CollatzConjecture.Ceiling.TritPeakSlope

namespace CollatzConjecture.Ceiling.TritPeakSlope
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritCollision SparseTritDeficit
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open TritBandScreen (bandScale band_scale_grows)
open InwardBalance (max_before escapeRate escape_law free_total)
open SquareRootClock (DepthBound)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

/-- Admissible fixed thresholds pay the initial excess and have
summable cost on the sparse set. -/
def swellAdmissible (F : ℕ → ℝ) :=
  (∀ y, 0 ≤ F y) ∧ Summable (fun y => max (TaoDensity.H y - F y) 0) ∧
  Summable (fun y => if reefZone y then F y else 0)

noncomputable def swellAt (F : ℕ → ℝ) (k y : ℕ) :=
  if Odd y ∧ y < 3^k then TaoDensity.H y - min (hRow k y) (F y) else 0

noncomputable def swellLimit (F : ℕ → ℝ) (y : ℕ) :=
  if Odd y then TaoDensity.H y - min (rootValue y) (F y) else 0

noncomputable def swellBill (F : ℕ → ℝ) (y : ℕ) :=
  reefEnvelope y + max (TaoDensity.H y - F y) 0 + if reefZone y then F y else 0

lemma swell_at_limit (F : ℕ → ℝ) (y : ℕ) :
    Tendsto (fun k => swellAt F k y) atTop (𝓝 (swellLimit F y)) := by
  by_cases a : Odd y
  · have hy : 0 < y := Nat.pos_of_ne_zero (fun e => by simp [e] at a)
    have h : Tendsto (fun k => hRow k y) atTop (𝓝 (rootValue y)) := by
      have g := (positive_integer_trace y hy).div_const (y:ℝ)
      rwa [mul_div_cancel_right₀ _ (by positivity)] at g
    simp only [swellLimit,ite_eq_left a]
    refine (tendsto_const_nhds.sub (h.min tendsto_const_nhds)).congr' ?_
    filter_upwards [eventually_gt_atTop y] with k hk
    have hh := hk.trans_le ((Nat.lt_two_pow_self (n:=k)).le.trans
      (Nat.pow_le_pow_left (by decide : 2 ≤ 3) _))
    exact (ite_eq_left (And.intro a hh)).symm
  simp [swellAt,swellLimit,a]

lemma swell_bill_sum (p : DepthBound C) (h : swellAdmissible F) : Summable (swellBill F) :=
  ((reef_env_sum p).add h.2.1).add h.2.2

lemma swell_error (p : DepthBound C) (h : swellAdmissible F) (e : 0 < k) (y : ℕ) :
    ‖swellAt F k y‖ ≤ swellBill F y := by
  have v : 0 ≤ if reefZone y then F y else 0 := by split;exact h.1 _;exact le_rfl
  have w := reef_env_nn y
  have u := le_max_right (TaoDensity.H y - F y) 0
  have z := le_max_left (TaoDensity.H y - F y) 0
  rw [swellAt,swellBill,Real.norm_eq_abs]
  split
  · rename_i g
    have hg := (fits_trits e).mpr g.2
    have he : hRow k y = shiftedH (k-kk y) y := by rw [hRow,shiftedH,Nat.add_sub_of_le hg]
    have f (a b c : ℝ) : a - min b c = max (a-b) (a-c) := by
      rcases le_total b c with t|t
      · rw [min_eq_left t,max_eq_left (by linarith)]
      rw [min_eq_right t,max_eq_right (by linarith)]
    rw [he,abs_le,f]
    constructor
    · by_cases a : reefZone y
      · rw [ite_eq_left a]
        exact le_trans (by linarith only [w,u,H_nonneg y]) (le_max_right ..)
      have hd := reef_off p a (k-kk y)
      rw [Real.norm_eq_abs] at hd
      exact le_trans (by linarith only [u,v,(le_abs_self _).trans hd]) (le_max_left ..)
    exact max_le (by linarith only [u,v,reef_all p (k-kk y) y]) (by linarith only [z,v,w])
  rw [abs_zero]
  exact add_nonneg (add_nonneg w u) v

end CollatzConjecture.Ceiling.TritPeakSlope

namespace CollatzConjecture.Ceiling.TritPeakSlope
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritCollision SparseTritDeficit
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open TritBandScreen (bandScale band_scale_grows)
open InwardBalance (max_before escapeRate escape_law free_total)
open SquareRootClock (DepthBound)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

noncomputable def swellSum (F : ℕ → ℝ) (k : ℕ) :=
  ∑ y ∈ range (3^k), if Odd y then max (hRow k y - F y) 0 else 0

lemma swell_identity (F : ℕ → ℝ) (hk : 0 < k) :
    swellSum F k - swellSigned k = ∑' y, swellAt F k y := by
  have g : ∀ y ∉ range (3^k), swellAt F k y = 0 := by
    intro y hy
    exact ite_eq_right (fun v => hy (mem_range.mpr v.2))
  rw [tsum_eq_sum g,swellSum,swellSigned,oddReading,← sum_sub_distrib]
  refine sum_congr rfl fun y hy => ?_
  have hl := mem_range.mp hy
  by_cases a : Odd y
  · rw [ite_eq_left a,ite_eq_left a,one_mul,pulse_inside ((fits_trits hk).mpr hl),
      swellAt,ite_eq_left (And.intro a hl)]
    rcases le_total (hRow k y) (F y) with q|q
    · rw [max_eq_right (sub_nonpos.mpr q),min_eq_left q];ring
    rw [max_eq_left (sub_nonneg.mpr q),min_eq_right q];ring
  simp [a,swellAt]

theorem swell_correction (h : swellAdmissible F) :
    Tendsto (fun k => swellSum F k - swellSigned k) atTop (𝓝 (∑' y, swellLimit F y)) := by
  obtain ⟨C,p⟩ : ∃ C, DepthBound C := h_osc
  have t : Tendsto (fun k => ∑' y, swellAt F k y) atTop (𝓝 (∑' y, swellLimit F y)) :=
    tendsto_tsum_of_dominated_convergence (swell_bill_sum p h) (swell_at_limit F)
      ((eventually_gt_atTop 0).mono (fun _ hk => swell_error p h hk))
  exact t.congr' ((eventually_gt_atTop 0).mono (fun _ hk => (swell_identity F hk).symm))

theorem swell_slope (h : swellAdmissible F) :
    Tendsto (fun k => swellSum F (k+1) - swellSum F k) atTop (𝓝 netLimit) := by
  have t := swell_correction h
  have v := swell_increment.add ((t.comp (tendsto_add_atTop_nat 1)).sub t)
  rw [sub_self,add_zero] at v
  refine v.congr fun k => ?_
  simp only [Function.comp_apply]
  ring

lemma swell_admissible : swellAdmissible swellCut :=
  ⟨swell_cut_nn,swell_leak_sum,swell_zone_sum⟩

/-- A nonnegative statistic of one complete trit table.
The threshold in h_k(y) is the FOURTH power of the length
of the positive integer y, not of the table depth k. -/
noncomputable def peakTotal (k : ℕ) :=
  ∑ y ∈ range (3^k), if Odd y then max (h k y - (kk y:ℝ)^4) 0 / y else 0

lemma peak_as_sum (k : ℕ) : peakTotal k = swellSum swellCut k := by
  refine sum_congr rfl fun y _ => ?_
  split
  · have g := Nat.cast_nonneg (α:=ℝ) y
    rw [hRow,swellCut,← sub_div]
    rcases le_total (h k y - (kk y:ℝ)^4) 0 with q|q
    · rw [max_eq_right q,zero_div,max_eq_right (div_nonpos_of_nonpos_of_nonneg q g)]
    rw [max_eq_left q,max_eq_left (div_nonneg q g)]
  rfl

theorem peak_increment :
    Tendsto (fun k => peakTotal (k+1)-peakTotal k) atTop (𝓝 netLimit) := by
  simp_rw [peak_as_sum]
  exact swell_slope swell_admissible

end CollatzConjecture.Ceiling.TritPeakSlope

namespace CollatzConjecture.Ceiling.TritPeakSlope
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace RayAccounting OddTableSquare TritCollision SparseTritDeficit
open Fork FirstExitPredecessors
open Frontier hiding flag path_limit
open TritBandScreen (bandScale band_scale_grows)
open InwardBalance (max_before escapeRate escape_law free_total)
open SquareRootClock (DepthBound)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {k b d q : ℕ} {S A B G : Finset ℕ}
variable {P : ℕ → Prop} {C : ℝ} {w : ℕ → ℝ}

variable {F : ℕ → ℝ} {a₁ a₂ : ℝ}

/-- The nonnegative test uses just a pair of finite tables.
Arbitrarily small upper bounds along any sequence suffice. -/
def PeakGrowthTest :=
  ∀ ε : ℝ, 0 < ε → ∀ M : ℕ, ∃ k ≥ M, peakTotal (k+1) ≤ peakTotal k + ε

theorem peak_growth_iff : PeakGrowthTest ↔ NoDivergentOrbit := by
  constructor
  · intro test x _
    by_contra v
    have l := net_pos v
    obtain ⟨M,h⟩ := eventually_atTop.mp (peak_increment.eventually
      (lt_mem_nhds (half_lt_self l)))
    obtain ⟨k,hk,hp⟩ := test (netLimit/2) (half_pos l) M
    exact (h k hk).not_ge (by linarith only [hp])
  intro q ε e M
  have t := peak_increment
  rw [net_zero q] at t
  obtain ⟨n,k,v⟩ := ((eventually_ge_atTop M).and (t.eventually (gt_mem_nhds e))).exists
  exact ⟨n,k,by linarith only [v]⟩

theorem peak_average :
    Tendsto (fun k : ℕ => (k⁻¹:ℝ)*peakTotal k) atTop (𝓝 netLimit) :=
  increment_mean peak_increment

/-- Return to the project's escape density. -/
theorem peak_rate :
    ∃ c : ℝ, 0 < c ∧
      c*(scale*escapeRate) ≤ netLimit ∧ netLimit ≤ scale*escapeRate ∧
      Tendsto (fun k => peakTotal (k+1)-peakTotal k) atTop (𝓝 netLimit) := by
  obtain ⟨c,l,h,g⟩ := net_rate
  exact ⟨c,l,h,g,peak_increment⟩

end CollatzConjecture.Ceiling.TritPeakSlope
