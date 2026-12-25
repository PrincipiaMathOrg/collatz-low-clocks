import Collatz.Community.Ledger.IntegerEntryTrace
import Collatz.Community.Ledger.UniformLandingFloor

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
# One positive lower bound at every integer coprime to 3

For the project's h k y and for all y coprime to 3, the limit as k tends
to infinity is bounded below by the same positive constant.
This includes even y and periodic y. Compare Matthew Hart n-d9bdcaa9fd
item (11). The theorem unit_trace_floor is stated for traceValue, the
limit in IntegerTritTrace.positive_integer_trace.

The path census uses the project's port of Lech Mazur's work through
UniformLandingFloor, with the estimates repeated here for a stricter
label. A selected odd path has first-visit product at least one half,
uniformly in depth. Read that product from the first entry above the
target, then send the cutoff to infinity in IntegerEntryTrace.entry_hit_lower.
The short odd predecessor argument covers the even targets.

An upper bound of comparable strength is not claimed.
-/

namespace CollatzConjecture.Ceiling.UniformTraceFloor
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open UniformLandingFloor FirstExitPredecessors Erdos1135.Tao
open Erdos1135.ND.PositiveDensity NDGeom2ShiftedWideSymmetricRootSideUniformFloorState
open MovingLanding (entry entry_above entry_le entry_positive entry_totals entryCell EntryLaw has_entry_law)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {b d q : ℕ}

/-!
## Discounting a selected physical path

The estimate uses the actual lower bound on every intermediate
odd state. Only the odd arrows cost anything.
-/

lemma even_more (a x t : ℕ) :
    firstWeight a x ≤ firstWeight a (2^t*x) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ',mul_assoc]
    have h := step_lower a (2*(2^t*x))
    rw [even_factor,T_even,one_mul] at h
    exact ih.trans h

lemma odd_cost_bound (a : ℕ) (o : Odd x) :
    firstWeight a (syracuse x) - firstWeight a x ≤ 1/(3*(x:ℝ)+1) := by
  obtain ⟨s,hs⟩ := Nat.exists_eq_succ_of_ne_zero (syracuseExponent_pos_of_odd o).ne'
  have e : T x = 2^s*syracuse x := by
    have := T_odd o
    rw [← two_pow_syracuseExponent_mul_syracuse,hs,pow_succ',mul_assoc] at this
    omega
  have g : firstWeight a (syracuse x) ≤ firstWeight a (T x) := e.symm ▸ even_more a _ s
  have h := step_lower a x
  have f : 1-factor x = 1/(3*(x:ℝ)+1) := by
    rw [factor,ite_eq_left o]
    field_simp
    ring
  have t := mul_le_of_le_one_left (show 0 ≤ 1-factor x from sub_nonneg.mpr (factor_le _))
    (first_range a (T x)).2
  linarith only [g,h,t,f]

lemma above_numeric (h : AboveSeed x r d b) (l : 16^b*8 < r) (o : Odd x) (t : i ≤ d) :
    8*((11:ℝ)/10)^(d-i) ≤ ((syracuse^[i] x:ℕ):ℝ) := by
  have t0 := Real.log_lt_log (by positivity : 0 < (16:ℝ)^b*8)
    (by exact_mod_cast l : (16:ℝ)^b*8 < r)
  have f : 2 ≤ Real.log 16 := by
    rw [show (16:ℝ) = 2^4 by norm_num,Real.log_pow]
    norm_num
    linarith only [Real.log_two_gt_d9]
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow] at t0
  have v := syracuse_iterate_odd i x o
  have g : Real.log ((11:ℝ)/10) ≤ 1/10 := by
    linarith only [Real.log_le_sub_one_of_pos (show (0:ℝ)<11/10 by norm_num)]
  refine (Real.log_le_log_iff (by positivity)
    (by exact_mod_cast v.pos : (0:ℝ)<((syracuse^[i] x:ℕ):ℝ))).mp ?_
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow]
  have z := mul_le_mul_of_nonneg_left g (Nat.cast_nonneg (α:=ℝ) (d-i))
  rw [Nat.cast_sub t] at z ⊢
  linarith only [t0,mul_le_mul_of_nonneg_left f (Nat.cast_nonneg (α:=ℝ) b),h i t,z]

lemma payment_at (h : AboveSeed x r d b) (l : 16^b*8 < r) (o : Odd x) (t : i ≤ d) :
    1/(3*((syracuse^[i] x:ℕ):ℝ)+1) ≤ (10/11:ℝ)^(d-i)/24 := by
  have e := above_numeric h l o t
  rw [show (10/11:ℝ) = ((11:ℝ)/10)⁻¹ by norm_num,inv_pow,← one_div,div_div]
  exact one_div_le_one_div_of_le (by positivity) (by linarith only [e])

end CollatzConjecture.Ceiling.UniformTraceFloor

namespace CollatzConjecture.Ceiling.UniformTraceFloor
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open UniformLandingFloor FirstExitPredecessors Erdos1135.Tao
open Erdos1135.ND.PositiveDensity NDGeom2ShiftedWideSymmetricRootSideUniformFloorState
open MovingLanding (entry entry_above entry_le entry_positive entry_totals entryCell EntryLaw has_entry_law)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {b d q : ℕ}

/-!
## A half-weight event containing every selected source

The visible event only asks about the entry at a fixed cutoff.
The bound is uniform as that cutoff tends to infinity.
-/

lemma sum_back_cost (d : ℕ) :
    (∑ i ∈ range (d+1), (10/11:ℝ)^(d-i)/24) ≤ 11/24 := by
  have e : (∑ i ∈ range (d+1), (10/11:ℝ)^(d-i)) =
      ∑ i ∈ range (d+1), (10/11:ℝ)^i := by
    refine sum_bij' (fun i _ => d-i) (fun i _ => d-i) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
    all_goals intro i h;rw [mem_range] at h;try rw [mem_range]
    all_goals omega
  rw [← sum_div,e,geom_sum_eq (by norm_num : (10/11:ℝ) ≠ 1)]
  rw [show (10/11:ℝ)-1 = -(1/11:ℝ) by norm_num]
  linarith [show 0 ≤ (10/11:ℝ)^(d+1) by positivity]

lemma good_discount (g : Odd a) (o : Odd x) (q : ParentOf a r)
    (v : syracuse^[d] x = r) (h : AboveSeed x r d b) (l : 16^b*8 < r) :
    1/2 ≤ firstWeight a x := by
  let f (i : ℕ) := firstWeight a (syracuse^[i] x)
  have w (i : ℕ) (u : i ∈ range (d+1)) :
      f (i+1)-f i ≤ (10/11:ℝ)^(d-i)/24 := by
    unfold f
    rw [Function.iterate_succ_apply']
    exact (odd_cost_bound a (syracuse_iterate_odd _ x o)).trans
      (payment_at h l o (Nat.le_of_lt_succ (mem_range.mp u)))
  have e := (sum_le_sum w).trans (sum_back_cost d)
  rw [sum_range_sub] at e
  have t : f (d+1) = 1 := by
    unfold f
    rw [Function.iterate_succ_apply',v,parent_step g q,at_anchor]
  have z : f 0 = firstWeight a x := rfl
  linarith only [t,z,e]

def HalfAt (a R x : ℕ) := 1/2 ≤ firstWeight a (entry R x)

theorem half_sources
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap : ℕ → ℕ) (n : ℕ)
    (shift : (U.forwardIterate cap n).state.Label → ℕ) (K : ℕ)
    (p : a ≤ R) (u : Odd a)
    (root : ∀ i, ParentOf a (U.state.root i))
    (above : ∀ i, 16^U.floor*8 < U.state.root i) :
    ∀ x ∈ U.fullTerminalSources cap n shift K, HalfAt a R x := by
  intro x h
  obtain ⟨z,_,rfl⟩ := mem_image.mp h
  let t := U.fullTerminalPath cap n shift K z
  exact (good_discount u t.sourceOdd (root _) t.terminal_eq
    (terminalPath_lower U cap n shift K z) (above _)).trans (high_lower p _)

end CollatzConjecture.Ceiling.UniformTraceFloor

namespace CollatzConjecture.Ceiling.UniformTraceFloor
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open UniformLandingFloor FirstExitPredecessors Erdos1135.Tao
open Erdos1135.ND.PositiveDensity NDGeom2ShiftedWideSymmetricRootSideUniformFloorState
open MovingLanding (entry entry_above entry_le entry_positive entry_totals entryCell EntryLaw has_entry_law)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {b d q : ℕ}

/-!
Apply the fixed-column proof of LandingColumns and FanAverage to
the test on the first entry. The cutoff is fixed throughout.
-/

noncomputable def halfBit (R a x : ℕ) : ℝ :=
  if HalfAt a R x then 1 else 0

def HalfMass (R a : ℕ) (d : ℝ) : Prop :=
  Tendsto (positiveStartsFraction (fun x => HalfAt a R x)) atTop (𝓝 d)

lemma halfBit_bounds (R a x : ℕ) :
    0 ≤ halfBit R a x ∧ halfBit R a x ≤ 1 := by
  unfold halfBit
  split <;> norm_num

lemma halfBit_shift (R a u : ℕ) :
    Tendsto (dis (halfBit R a) u) atTop (𝓝 0) :=
  late_shift (fun x => (halfBit_bounds R a x).1) (fun x => (halfBit_bounds R a x).2)
    R (fun _ q => if_congr (show HalfAt a R (T _) ↔ HalfAt a R _ by unfold HalfAt;rw [entry_above q]) rfl rfl) u

variable {d : ℝ}

lemma HalfMass.mean (p : HalfMass R a d) :
    Tendsto (Av (halfBit R a)) atTop (𝓝 d) := by
  let f := halfBit R a
  let P := fun x => HalfAt a R x
  have t : Tendsto (positiveStartsFraction P) atTop (𝓝 d) := p
  have v : Tendsto (fun n => positiveStartsFraction P n - Av f n) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (halfBit_shift R a 1)
    filter_upwards with n
    have e : positiveStartsFraction P n = (∑ x ∈ range n, f (x+1))/n := by
      simp only [positiveStartsFraction,P,f,halfBit,sum_boole]
    rw [e,Av,← sub_div,← sum_sub_distrib,Real.norm_eq_abs,abs_div,
      show |(n:ℝ)| = (n:ℝ) from abs_of_nonneg (Nat.cast_nonneg n)]
    exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs ..) (by positivity)
  simpa only [sub_sub_cancel,sub_zero] using t.sub v

variable {ε : ℝ}

theorem half_columns (p : HalfMass R a d) (q : ℕ) (l : 0 < q) (e : 0 < ε) :
    ∀ᶠ t : ℕ in atTop, ∀ i ∈ range q, columnSum (halfBit R a) q t i ≤ (d+ε)*t := by
  let f := halfBit R a
  let δ := ε/3
  have j : 0 < δ := by unfold δ;positivity
  have b : ∀ᶠ n in atTop, ∀ i ∈ range q, dis f i n < δ/q :=
    (eventually_all_finset _).mpr fun i _ =>
      (halfBit_shift R a i).eventually (gt_mem_nhds (by positivity))
  have g : ∀ᶠ n in atTop, Av f n < d+δ :=
    p.mean.eventually (gt_mem_nhds (by linarith))
  filter_upwards [eventually_gt_atTop 0,(tendsto_mul_nat l).eventually b,
    (tendsto_mul_nat l).eventually g] with t u h w
  rw [Av,div_lt_iff₀ (by positivity : 0 < ((q*t:ℕ):ℝ))] at w
  rw [show d+ε = d+3*δ by unfold δ;ring]
  refine one_column l ?_ w.le
  intro i r
  have v := h i r
  rw [dis,div_lt_iff₀ (by positivity : 0 < ((q*t:ℕ):ℝ)),Nat.cast_mul,
    ← mul_assoc,div_mul_cancel₀ _ (by positivity)] at v
  exact (column_compare f l t i).trans v.le

def HalfCap (R a m Y : ℕ) (d : ℝ) : Prop :=
  ∀ j, (∑ x ∈ range Y, halfBit R a x * fanPrice m j x) ≤ (2/3)*d*Y

theorem half_coarse (p : HalfMass R a d) (m : ℕ) (e : 0 < ε) :
    ∀ᶠ t in atTop, HalfCap R a m (3^m*t) (d+ε) := by
  filter_upwards [half_columns p (3^m) (by positivity) e] with t u
  intro j
  have v := periodic_upper (fun z => ndSyracuseUnitReferenceDensity m (ndTerminalResidueFan m j z))
    (fun _ => ndSyracuseUnitReferenceDensity_nonneg _ _)
    ((terminalResidueFan_fullMean ..).trans (unitReferenceDensity_fullMean_eq m)) u
  simpa only [terminalResidueFan_natCast,fanPrice] using v

lemma half_fan {Y : ℕ} (p : HalfCap R a m Y d) {S : Finset ℕ}
    (h : ∀ x ∈ S, x < Y ∧ HalfAt a R x) (j : ℕ) :
    ∑ x ∈ S, fanPrice m j x ≤ (2/3)*d*Y := by
  have q : ∑ x ∈ S, fanPrice m j x = ∑ x ∈ S, halfBit R a x * fanPrice m j x :=
    sum_congr rfl fun x u => by rw [halfBit,ite_eq_left (h x u).2,one_mul]
  rw [q]
  exact (sum_le_sum_of_subset_of_nonneg (fun x u => mem_range.mpr (h x u).1)
    (fun _ _ _ => mul_nonneg (halfBit_bounds ..).1 (fan_nonneg ..))).trans (p j)

end CollatzConjecture.Ceiling.UniformTraceFloor

namespace CollatzConjecture.Ceiling.UniformTraceFloor
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open UniformLandingFloor FirstExitPredecessors Erdos1135.Tao
open Erdos1135.ND.PositiveDensity NDGeom2ShiftedWideSymmetricRootSideUniformFloorState
open MovingLanding (entry entry_above entry_le entry_positive entry_totals entryCell EntryLaw has_entry_law)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {b d q : ℕ}

/-!
Adapted from LandingCensus and FineLanding, using the same physical
source estimates of Lech Mazur, 2026, Apache-2.0. Keep just the
half-weight event on sources. No variable conductor averaging.
-/

theorem half_census
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap : ℕ → ℕ) (n : ℕ)
    (shift : (U.forwardIterate cap n).state.Label → ℕ) (K : ℕ)
    (hseed : ∀ i k, 0 < k → (Erdos1135.Tao.syracuse^[k]) (U.state.root i) ≠ U.state.root i)
    (X : ℝ) (hX : 0 < X)
    (hsource : ∀ z : U.FullTerminalAt cap n shift K,
      X ≤ (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z : ℝ) ∧
      (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z : ℝ) < 32 * X)
    {Y : ℕ} (size : (Y:ℝ) = 32 * X)
    (landing : ∀ x ∈ U.fullTerminalSources cap n shift K, HalfAt a R x)
    {d : ℝ} (f : HalfCap R a m Y d) (j : ℕ) :
    letI := (U.forwardIterate cap n).state.labelFintype
    (∑ z : U.FullTerminalAt cap n shift K,
      ndGeom2PredictableRootSideBoundedOvershootIncidenceWeight
        (U.forwardIterate cap n).state.outerWeight z *
        fanPrice m j (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z)) ≤
      (64/3)*U.parentSourcePotential*d := by
  let _ := (U.forwardIterate cap n).state.labelFintype
  have g : ∀ x ∈ U.fullTerminalSources cap n shift K, x < Y ∧
      HalfAt a R x := by
    intro x h
    refine ⟨?_,landing x h⟩
    obtain ⟨z,_,rfl⟩ := mem_image.mp h
    exact_mod_cast (hsource z).2.trans_eq size.symm
  have t := U.fullTerminal_weighted_source_charge_of_nonreturningSeed cap n shift K hseed
    X hX (fun z => (hsource z).1) (fanPrice m j) (fan_nonneg m j)
  refine t.trans ((mul_le_mul_of_nonneg_left (half_fan f g j)
    (div_nonneg U.frozenSourcePotential_nonneg hX.le)).trans_eq ?_)
  rw [size]
  field_simp
  ring

theorem half_fine
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap : ℕ → ℕ) (n : ℕ)
    (shift : (U.forwardIterate cap n).state.Label → ℕ) (K J : ℕ)
    (hseed : ∀ i k, 0 < k → (Erdos1135.Tao.syracuse^[k]) (U.state.root i) ≠ U.state.root i)
    (v : U.FullTerminalAt cap n shift K → ℝ)
    (hv : ∀ z, 0 ≤ v z)
    (hvw : ∀ z, v z ≤ ndGeom2PredictableRootSideBoundedOvershootIncidenceWeight
      (U.forwardIterate cap n).state.outerWeight z)
    (m k : ℕ) (hmk : m ≤ k) (X : ℝ) (hX : 0 < X)
    (hQ : ((3 ^ k : ℕ) : ℝ) ≤ X)
    (hsource : ∀ z : U.FullTerminalAt cap n shift K,
      X ≤ (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z : ℝ) ∧
      (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z : ℝ) < 32 * X)
    (epsilon : ℝ) (he : 0 ≤ epsilon)
    (hL1 : ndTernaryUniformMean k (fun y => |ndSyracuseUnitReferenceDensity k y -
      ndSyracuseUnitReferenceDensity m (Erdos1135.Tao.taoZModThreeProjection hmk y)|) ≤ epsilon)
    {Y : ℕ} (size : (Y:ℝ) = 32 * X)
    (landing : ∀ x ∈ U.fullTerminalSources cap n shift K, HalfAt a R x)
    {d : ℝ} (hd : 0 ≤ d) (f : HalfCap R a m Y d) :
    letI := (U.forwardIterate cap n).state.labelFintype
    (∑ z : U.FullTerminalAt cap n shift K, v z *
        ∑ j : Fin J, (1 / 4 : ℝ) ^ j.val * ndSyracuseUnitReferenceDensity k
          (ndTerminalSourceFan j.val
            (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z) : ZMod (3 ^ k))) ≤
      (256 / 9 : ℝ) * U.parentSourcePotential * d +
        44 * U.parentSourcePotential * epsilon := by
  classical
  let _ := (U.forwardIterate cap n).state.labelFintype
  let source := fun z : U.FullTerminalAt cap n shift K =>
    ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z
  let delta := fun y : ZMod (3 ^ k) => |ndSyracuseUnitReferenceDensity k y -
    ndSyracuseUnitReferenceDensity m (Erdos1135.Tao.taoZModThreeProjection hmk y)|
  have hstep (j : ℕ) :
      (∑ z, v z * ndSyracuseUnitReferenceDensity k
        (ndTerminalSourceFan j (source z) : ZMod (3 ^ k))) ≤
      (64/3)*U.parentSourcePotential*d + 33 * U.parentSourcePotential * epsilon := by
    let psi := fun y : ZMod (3 ^ k) => delta (ndTerminalResidueFan k j y)
    have hp : ∀ y, 0 ≤ psi y := fun _ => abs_nonneg _
    have hmean : ndTernaryUniformMean k psi ≤ epsilon := by
      rw [show psi = (fun y => delta (ndTerminalResidueFan k j y)) from rfl,
        terminalResidueFan_fullMean]
      exact hL1
    have hc := U.fullTerminal_weighted_residue_census_of_nonreturningSeed cap n shift K hseed
      k X hX hQ hsource psi hp
    have hc' : (∑ z, v z * psi (source z : ZMod (3 ^ k))) ≤
        33 * U.parentSourcePotential * epsilon := by
      apply le_trans (Finset.sum_le_sum (fun z _ => mul_le_mul_of_nonneg_right (hvw z) (hp _)))
      exact hc.trans (mul_le_mul_of_nonneg_left hmean
        (mul_nonneg (by norm_num) U.frozenSourcePotential_nonneg))
    have hb := half_census U cap n shift K hseed X hX hsource size landing f j
    have low : (∑ z, v z * fanPrice m j (source z)) ≤ (64/3)*U.parentSourcePotential*d := by
      exact (Finset.sum_le_sum (fun z _ =>
        mul_le_mul_of_nonneg_right (hvw z) (fan_nonneg m j (source z)))).trans hb
    have hpoint (x : ℕ) : ndSyracuseUnitReferenceDensity k
        (ndTerminalSourceFan j x : ZMod (3 ^ k)) ≤ fanPrice m j x + psi (x : ZMod (3 ^ k)) := by
      dsimp [psi, delta, fanPrice]
      rw [terminalResidueFan_natCast,Erdos1135.Tao.taoZModThreeProjection_natCast]
      exact sub_le_iff_le_add'.mp (le_abs_self _)
    calc
      _ ≤ ∑ z, v z * (fanPrice m j (source z) + psi (source z : ZMod (3 ^ k))) :=
        Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hpoint _) (hv z)
      _ ≤ _ := by
        simp_rw [mul_add]
        rw [Finset.sum_add_distrib]
        exact add_le_add low hc'
  let B := (64/3)*U.parentSourcePotential*d + 33 * U.parentSourcePotential * epsilon
  have hB : 0 ≤ B := add_nonneg
    (mul_nonneg (mul_nonneg (by norm_num) U.frozenSourcePotential_nonneg) hd)
    (mul_nonneg (mul_nonneg (by norm_num) U.frozenSourcePotential_nonneg) he)
  calc
    _ = ∑ j : Fin J, (1 / 4 : ℝ) ^ j.val *
        ∑ z, v z * ndSyracuseUnitReferenceDensity k
          (ndTerminalSourceFan j.val (source z) : ZMod (3 ^ k)) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro z _
      dsimp [source]
      ring
    _ ≤ ∑ j : Fin J, (1 / 4 : ℝ) ^ j.val * B :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hstep _) (by positivity)
    _ = (∑ j : Fin J, (1 / 4 : ℝ) ^ j.val) * B := (Finset.sum_mul _ _ _).symm
    _ ≤ (4 / 3 : ℝ) * B := mul_le_mul_of_nonneg_right (terminal_fan_coeff_sum_le J) hB
    _ = _ := by dsimp [B]; ring

end CollatzConjecture.Ceiling.UniformTraceFloor

namespace CollatzConjecture.Ceiling.UniformTraceFloor
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open UniformLandingFloor FirstExitPredecessors Erdos1135.Tao
open Erdos1135.ND.PositiveDensity NDGeom2ShiftedWideSymmetricRootSideUniformFloorState
open MovingLanding (entry entry_above entry_le entry_positive entry_totals entryCell EntryLaw has_entry_law)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {b d q : ℕ}

/-!
Adapted from CoreUpper and CorePass using the same marked mass and
physical windows of Lech Mazur, 2026, Apache-2.0. In this application
the seed height depends on a alone, independently of the cutoff R.
-/

theorem half_core
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap width : ℕ → ℕ) (n K m k : ℕ) (hmk : m ≤ k) (hk : k ≤ (U.forwardIterate cap n).floor)
    (hseed : ∀ i k, 0 < k → (Erdos1135.Tao.syracuse^[k]) (U.state.root i) ≠ U.state.root i)
    {C : ℝ} (hC : 0 ≤ C) (hmix : ndExplicitQuadraticMixingAt C m)
    (X : ℝ) (hX : 0 < X)
    (hi : ∀ i : (U.forwardIterate cap n).state.Label,
      ndGeom2ShiftedWideSymmetricPhysicalIntervalMin (U.forwardIterate cap n).floor
        ((U.forwardIterate cap n).state.root i) < X ∧
      X ≤ ndGeom2ShiftedWideSymmetricPhysicalIntervalMax (U.forwardIterate cap n).floor
        ((U.forwardIterate cap n).state.root i))
    (hmark : (2/3:ℝ) ≤ U.forwardCoreTerminalGoodDepthShiftUnitMass cap width n K k X hX hi)
    {Y : ℕ} (size : (Y:ℝ) = 32 * X)
    (p : a ≤ R) (u : Odd a)
    (root : ∀ i, ParentOf a (U.state.root i))
    (above : ∀ i, 16^U.floor*8 < U.state.root i)
    {d : ℝ} (hd : 0 ≤ d) (f : HalfCap R a m Y d) :
    (2/3:ℝ) ≤ (256/9)*U.parentSourcePotential*d + 44*U.parentSourcePotential*(C/(m:ℝ)^2) := by
  let V := U.forwardIterate cap n
  let _ := V.state.labelFintype
  let shift := V.fullTerminalShift X hX hi
  have hOrig := ((by norm_num : (0:ℝ)<2/3).trans_le hmark).trans_le
    (U.forwardGoodDepthShiftUnitMass_le_original cap width n K k X hX hi)
  have hQ := U.terminal_conductor_room_of_pos_mark cap width n K k hk X hX hi hOrig
  have w := half_sources U cap n shift 1 p u root above
  refine hmark.trans ((U.forwardGoodDepthShiftUnitMass_le_full_cap_one_fan
    cap width n K k X hX hi).trans ?_)
  exact half_fine U cap n shift 1 (K/2+1) hseed
    (U.fullGoodCoreTerminalWeight cap width n shift 1)
    (U.fullGoodCoreTerminalWeight_nonneg cap width n shift 1)
    (U.fullGoodCoreTerminalWeight_le_original cap width n shift 1)
    m k hmk X hX hQ.le (fun z => V.fullTerminal_source_window X hX hi z)
    (C/(m:ℝ)^2) (by positivity) (hmix k hmk) size w hd f

theorem half_large
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap : ℕ → ℕ) (he : U.rootSpan 0) (hcap : ∀ n, cap n ≤ 17 * (n + 1))
    (hseed : ∀ i k, 0 < k → (Erdos1135.Tao.syracuse^[k]) (U.state.root i) ≠ U.state.root i)
    (hroot : ∀ i, U.state.root i = r)
    (hgood : ∀ n ≥ N,
      let V := U.forwardIterate cap n;
      ∀ (X : ℝ) (hX : 0 < X)
        (hi : ∀ i : V.state.Label,
          ndGeom2ShiftedWideSymmetricPhysicalIntervalMin V.floor (V.state.root i) < X ∧
          X ≤ ndGeom2ShiftedWideSymmetricPhysicalIntervalMax V.floor (V.state.root i)),
        (2/3:ℝ) ≤ U.forwardCoreTerminalGoodDepthShiftUnitMass
          cap ndRootCoreWidth n (cap n) (V.floor / 4) X hX hi)
    (p : a ≤ R) (u : Odd a)
    (root : ParentOf a r) (above : 16^U.floor*8 < r)
    {d C : ℝ} (f : HalfMass R a d) (hd : 0 ≤ d)
    (hC : 0 ≤ C) (hmix : ndExplicitQuadraticMixingAt C m) (hm : 1 ≤ m) :
    (2/3:ℝ) ≤ (256/9)*U.parentSourcePotential*(d+1/m) +
      44*U.parentSourcePotential*(C/(m:ℝ)^2) := by
  let J := N + 2 * m + 20 * 10 ^ 9
  let H := ndExplicitRootIntervalHeight U.floor 17 r J
  have hH := U.iterate_physicalIntervalMax_le_explicit cap 17 r hcap
    (fun i => (hroot i).le) J
  have hN : 1000000000 * (0 + 17 + 3) ≤ J := by dsimp [J];omega
  obtain ⟨t,t0,ht⟩ := ((eventually_ge_atTop (32*(H+1))).and
    (half_coarse f m (by positivity : (0:ℝ) < 1 / m))).exists
  let Y := 3^m*t
  have hy : 32*(H+1) ≤ Y := t0.trans (Nat.le_mul_of_pos_left _ (by positivity))
  have hYlarge : 32*((H:ℝ)+1) ≤ Y := by exact_mod_cast hy
  let X := (Y:ℝ) / 32
  have hX : 0 < X := by dsimp [X]; linarith [Nat.cast_nonneg (α:=ℝ) H]
  have hHX : (H:ℝ) < X := by dsimp [X];linarith
  obtain ⟨n, hn, hi⟩ := U.exists_unstopped_generation_all_intervals_contain he cap hcap
    J hN X (fun i => (hH i).trans_lt hHX)
  have hif : ∀ i : (U.forwardIterate cap n).state.Label,
      ndGeom2ShiftedWideSymmetricPhysicalIntervalMin (U.forwardIterate cap n).floor
        ((U.forwardIterate cap n).state.root i) < X ∧
      X ≤ ndGeom2ShiftedWideSymmetricPhysicalIntervalMax (U.forwardIterate cap n).floor
        ((U.forwardIterate cap n).state.root i) := by
    rw [U.forwardIterate_eq_iterate cap n]
    exact hi
  have hr := U.explicitConductor_quarter_room cap m n (by dsimp [J] at hn; omega)
  exact half_core U cap ndRootCoreWidth n (cap n) m ((U.forwardIterate cap n).floor / 4)
    hr.1 hr.2 hseed hC hmix X hX hif (hgood n (by dsimp [J] at hn;omega) X hX hif)
    (show (Y:ℝ) = 32*X by dsimp [X];ring) p u
    (fun i => by rw [hroot];exact root) (fun i => by rw [hroot];exact above)
    (by positivity) ht

end CollatzConjecture.Ceiling.UniformTraceFloor

namespace CollatzConjecture.Ceiling.UniformTraceFloor
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open UniformLandingFloor FirstExitPredecessors Erdos1135.Tao
open Erdos1135.ND.PositiveDensity NDGeom2ShiftedWideSymmetricRootSideUniformFloorState
open MovingLanding (entry entry_above entry_le entry_positive entry_totals entryCell EntryLaw has_entry_law)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

variable {b d q : ℕ}

/-!
As in FirstLandingFloor, one and the same conductor works for all
roots. Here the denominator is the target itself, while the entry
cutoff R may be arbitrarily large.
-/

lemma HalfMass.nonnegative {d : ℝ} (p : HalfMass R a d) : 0 ≤ d := by
  unfold HalfMass at p
  apply ge_of_tendsto p
  filter_upwards with n
  unfold positiveStartsFraction
  positivity

theorem half_selected
    (C : ℕ) (hmix : Erdos1135.Tao.syracFineScaleMixingAt 6 (C:ℝ))
    (hb : 2^80 ≤ b) (hN : explicitLogarithmicSeedGeneration b C ≤ N)
    (u : Odd a) (g : ¬3 ∣ a) (p : a ≤ R) {d : ℝ} (f : HalfMass R a d) :
    ∃ r : ℕ, 16^b*(8*a) < r ∧ r ≤ seedFactor (16^b) (seedConductor b N) * (8*a) ∧
      Odd r ∧ ParentOf a r ∧ NoReturn r ∧ 3/128 ≤ (r:ℝ)*d := by
  obtain ⟨r, hr, hl, low, high, root, hnonreturn, _, hgood⟩ :=
    landing_seed u g (show a ≤ 8*a by omega) hb C hmix hN
  have hb200 : 200 ≤ b := (by norm_num : (200:ℕ) ≤ 2^80).trans hb
  let U := ndRootCoreSingletonState b r hb200 hr hl
  let cap := fun j : ℕ => 16 + j/100
  have he : U.rootSpan 0 := by intro i j; change r ≤ 2 ^ 0 * r; simp
  have hcap : ∀ j, cap j ≤ 17 * (j+1) := by
    intro j
    have hj := Nat.div_le_self j 100
    dsimp [cap]
    omega
  have hseed : ∀ i k, 0 < k → (Erdos1135.Tao.syracuse^[k]) (U.state.root i) ≠ U.state.root i :=
    fun _ => hnonreturn
  have hP : U.parentSourcePotential = (r : ℝ) := by
    change ndGeom2PredictableRootSideParentSourcePotential (Finset.univ : Finset Unit)
      (fun _ => (1 : ℝ)) (fun _ => r) = _
    simp [ndGeom2PredictableRootSideParentSourcePotential]
  refine ⟨r,low,high,hr,root,hnonreturn,?_⟩
  rw [← hP]
  apply conductor_limit (C:=C)
  intro m hm
  exact half_large U cap he hcap hseed (r:=r) (fun _ => rfl)
    (N:=explicitLogarithmicGoodMarkedStart b C N) hgood p u root
    ((Nat.mul_le_mul_left _ (show 8 ≤ 8*a by have := u.pos;omega)).trans_lt low) f
    f.nonnegative (Nat.cast_nonneg C) (explicitMixing_quadratic (Nat.cast_nonneg C) hmix hm) hm

/-- The order matters: a single absolute A works for every cutoff,
every eligible target and the natural density of that landing cell.
The constant is not intended for direct computation. -/
theorem half_floor :
    ∃ A : ℝ, 0 < A ∧ ∀ R a : ℕ, Odd a → ¬3 ∣ a → a ≤ R →
      ∀ d : ℝ, HalfMass R a d → 1 ≤ A*a*d := by
  let b := 2^80
  let C := explicitSyracuseMixingCoefficient
  let N := explicitLogarithmicSeedGeneration b C
  let S := seedFactor (16^b) (seedConductor b N)
  have hS : 0 < S := by unfold S seedFactor;positivity
  refine ⟨1024/3*(S:ℝ),by positivity,?_⟩
  intro R a u g p d f
  obtain ⟨r,_,t,_,_,_,q⟩ := half_selected C explicitSyracuseMixing_six
    (b:=b) le_rfl (N:=N) le_rfl u g p f
  have y : (r:ℝ) ≤ (S:ℝ)*(8*a) := by exact_mod_cast t
  linarith only [q,mul_le_mul_of_nonneg_right y f.nonnegative]

end CollatzConjecture.Ceiling.UniformTraceFloor

namespace CollatzConjecture.Ceiling.UniformTraceFloor
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open UniformLandingFloor FirstExitPredecessors Erdos1135.Tao
open Erdos1135.ND.PositiveDensity NDGeom2ShiftedWideSymmetricRootSideUniformFloorState
open MovingLanding (entry entry_above entry_le entry_positive entry_totals entryCell EntryLaw has_entry_law)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

/-!
## A lower bound on the integer trace, uniform in the positive unit

Combine the discount paid by a selected path with the boundary
calculation and send the entry cutoff to infinity only at the end.
-/

variable {π : ℕ → ℕ → ℝ} {d : ℝ}

noncomputable def goodEntries (a K : ℕ) :=
  (range (K+1)).filter fun y => 1/2 ≤ firstWeight a y

lemma half_law (p : EntryLaw π) (a K : ℕ) :
    HalfMass K a (∑ y ∈ goodEntries a K, π K y) := by
  have t := tendsto_finsetSum (f:=fun y n => entryCell K n y)
    (goodEntries a K) fun y _ => p K y
  have e : (fun x => HalfAt a K x) = fun x => entry K x ∈ goodEntries a K := by
    funext x
    have l : entry K x ∈ range (K+1) := mem_range.mpr (Nat.lt_succ_of_le (entry_le ..))
    rw [goodEntries,mem_filter,and_iff_right l]
    rfl
  unfold HalfMass
  rw [e]
  exact t.congr fun n => (entry_totals K n _).symm

lemma half_read (p : EntryLaw π) (o : 0 < a) (l : a ≤ K) :
    scale * ((∑ y ∈ goodEntries a K, π K y)/2) ≤ rootValue a + highLoss K := by
  refine le_trans (mul_le_mul_of_nonneg_left ?_ scale_pos.le) (entry_hit_lower p o l)
  have f : ∑ y ∈ goodEntries a K, firstWeight a y * π K y ≤
      ∑ y ∈ range (K+1), firstWeight a y * π K y :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun y _ _ =>
      mul_nonneg (first_range ..).1 (entry_positive p ..)
  refine le_trans ?_ f
  rw [show (∑ y ∈ goodEntries a K, π K y)/2 =
    (1/2)*(∑ y ∈ goodEntries a K, π K y) by ring,mul_sum]
  exact sum_le_sum fun y h =>
    mul_le_mul_of_nonneg_right (mem_filter.mp h).2 (entry_positive p ..)

theorem odd_trace_floor : ∃ c : ℝ, 0 < c ∧
    ∀ a : ℕ, Odd a → ¬3 ∣ a → c ≤ traceValue a := by
  obtain ⟨A,z,h⟩ := half_floor
  obtain ⟨π,p⟩ := has_entry_law
  have e := scale_pos
  refine ⟨scale/(2*A),by positivity,fun a o g => ?_⟩
  have t := (highLoss_limit.const_add (rootValue a)).mul_const (a:ℝ)
  rw [add_zero] at t
  refine ge_of_tendsto t ?_
  filter_upwards [eventually_ge_atTop a] with K l
  have r := mul_le_mul_of_nonneg_right (half_read p o.pos l) (Nat.cast_nonneg (α:=ℝ) a)
  have v := h K a o g l _ (half_law p _ _)
  rw [div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left v e.le,mul_le_mul_of_nonneg_right r z.le]

end CollatzConjecture.Ceiling.UniformTraceFloor

namespace CollatzConjecture.Ceiling.UniformTraceFloor
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerTritTrace IntegerEntryTrace
open UniformLandingFloor FirstExitPredecessors Erdos1135.Tao
open Erdos1135.ND.PositiveDensity NDGeom2ShiftedWideSymmetricRootSideUniformFloorState
open MovingLanding (entry entry_above entry_le entry_positive entry_totals entryCell EntryLaw has_entry_law)
open scoped Classical

variable {N H R K x y u v z a i j t L M n m s r : ℕ}

/-!
## Extend the trace floor to even and periodic positive units

This is the lower-bound assertion for integer roots in
Matthew Hart's n-d9bdcaa9fd. We use the community density and
predecessor estimates and actual first-entry products.
-/

theorem root_forward (x : ℕ) :
    factor x * rootValue x ≤ rootValue (T x) := by
  rw [← root_harmonic (show 2*T x < 2*T x+1 by omega),pushAt]
  have f : ∀ i ∈ range (2*T x+1), 0 ≤ pieceTo T factor rootValue (T x) i := by
    intro i _
    rw [pieceTo]
    split
    · exact mul_nonneg (factor_pos _).le (root_nonneg _)
    exact le_rfl
  refine le_trans ?_ (single_le_sum f (mem_range.mpr (shortcut_parent (x:=x) rfl)))
  rw [pieceTo,ite_eq_left rfl]

lemma root_half_step (x : ℕ) : rootValue (2*x) ≤ rootValue x := by
  simpa only [even_factor,one_mul,T_even] using root_forward (2*x)

lemma root_halving (x k : ℕ) : rootValue (2^k*x) ≤ rootValue x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',mul_assoc]
    exact (root_half_step _).trans ih

lemma odd_reverse (q : 2^t*y = 3*x+1) (o : Odd x) (l : 0 < t) :
    3*traceValue x ≤ (2:ℝ)^t*traceValue y := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero l.ne'
  have e : T x = 2^i*y := by
    rw [pow_succ',mul_assoc] at q
    have := T_odd o
    omega
  have g : factor x * rootValue x ≤ rootValue y :=
    (root_forward x).trans (e.symm ▸ root_halving y i)
  rw [factor,ite_eq_left o,div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at g
  have p : (2:ℝ)^(i+1)*y = 3*x+1 := by exact_mod_cast q
  rw [← p] at g
  unfold traceValue
  rw [Nat.succ_eq_add_one]
  linarith only [g]

lemma odd_unit_above (u : ¬3 ∣ y) :
    ∃ x t : ℕ, Odd x ∧ ¬3 ∣ x ∧ 0 < t ∧ t ≤ 4 ∧ 2^t*y = 3*x+1 := by
  have p : 0 < y := by omega
  have h : ∃ x t : ℕ, Odd x ∧ 0 < t ∧ t ≤ 2 ∧ 2^t*y = 3*x+1 := by
    by_cases v : y%3=2
    · exact ⟨2*y/3,1,Nat.odd_iff.mpr (by omega),by decide,by decide,by norm_num;omega⟩
    exact ⟨4*y/3,2,Nat.odd_iff.mpr (by omega),by decide,by decide,by norm_num;omega⟩
  obtain ⟨x,t,o,l,b,q⟩ := h
  by_cases a : 3 ∣ x
  · refine ⟨4*x+1,t+2,Nat.odd_iff.mpr (by omega),by omega,by omega,by omega,?_⟩
    rw [pow_add,mul_comm (2^t),mul_assoc,q]
    ring
  exact ⟨x,t,o,a,l,by omega,q⟩

theorem unit_trace_floor : ∃ c : ℝ, 0 < c ∧
    ∀ y : ℕ, ¬3 ∣ y → c ≤ traceValue y := by
  obtain ⟨c,p,h⟩ := odd_trace_floor
  refine ⟨3*c/16,by positivity,fun y u => ?_⟩
  obtain ⟨x,t,o,v,l,b,q⟩ := odd_unit_above u
  have e := (odd_reverse q o l).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) b)
    (show 0 ≤ traceValue y from mul_nonneg (root_nonneg _) (Nat.cast_nonneg _)))
  linarith only [h _ o v,e]

end CollatzConjecture.Ceiling.UniformTraceFloor
