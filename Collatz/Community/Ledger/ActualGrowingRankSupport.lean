import Collatz.Community.Ledger.CycleHarmonic
import Collatz.Community.Ledger.SharpFirstDifferenceSupport
import Collatz.Community.Ledger.GrowingRankMargins
import Collatz.Ledger.RankLift
import Collatz.Community.Ledger.PrimitiveCycleReduction

/-! Actual primitive integral cycle words cannot have growing first-difference supports confined to the derived short chronological blocks. The logarithmic measure remains explicit. -/


namespace CollatzConjecture.HV10ActualBridge

open RankLift BinaryAlphabet
open scoped BigOperators

def prefixDiscrepancy (w : List ℕ) (i : ℕ) : ℤ :=
  (w.length : ℤ) * ((w.take i).sum : ℤ) - (i : ℤ) * (w.sum : ℤ)

def CenteredWord (w : List ℕ) : Prop :=
  ∀ i ≤ w.length, i * w.sum ≤ w.length * (w.take i).sum

/-- Every nonempty word has a rotation whose prefix clock lies above its mean. -/
theorem exists_centered_rotation (w : List ℕ) (hw : w ≠ []) :
    ∃ t : ℕ, t < w.length ∧ CenteredWord (w.rotate t) := by
  classical
  have hn : 0 < w.length := List.length_pos_iff.mpr hw
  have hrange : (Finset.range w.length).Nonempty := ⟨0, Finset.mem_range.mpr hn⟩
  obtain ⟨t, ht, hmin⟩ := Finset.exists_min_image (Finset.range w.length)
    (prefixDiscrepancy w) hrange
  have htn : t < w.length := Finset.mem_range.mp ht
  have hzero : prefixDiscrepancy w t ≤ 0 := by
    simpa [prefixDiscrepancy] using hmin 0 (Finset.mem_range.mpr hn)
  have hminimal (j : ℕ) (hj : j ≤ w.length) :
      prefixDiscrepancy w t ≤ prefixDiscrepancy w j := by
    rcases lt_or_eq_of_le hj with hj | rfl
    · exact hmin j (Finset.mem_range.mpr hj)
    · simpa [prefixDiscrepancy] using hzero
  refine ⟨t, htn, ?_⟩
  intro i hi
  have hi' : i ≤ w.length := by simpa only [List.length_rotate] using hi
  have hrot : w.rotate t = w.drop t ++ w.take t :=
    List.rotate_eq_drop_append_take htn.le
  have hsrot : (w.rotate t).sum = w.sum := (List.rotate_perm w t).sum_eq
  rw [List.length_rotate, hsrot]
  by_cases hwrap : t + i ≤ w.length
  · have htake : ((w.rotate t).take i).sum = ((w.drop t).take i).sum := by
      rw [hrot, List.take_append_of_le_length]
      simp only [List.length_drop]
      omega
    have hadd : (w.take (t + i)).sum =
        (w.take t).sum + ((w.drop t).take i).sum := by
      rw [List.take_add, List.sum_append]
    have hsumnat : ((w.rotate t).take i).sum + (w.take t).sum =
        (w.take (t + i)).sum := by omega
    have hsum : (((w.rotate t).take i).sum : ℤ) + ((w.take t).sum : ℤ) =
        ((w.take (t + i)).sum : ℤ) := by exact_mod_cast hsumnat
    have hmul := congrArg (fun z : ℤ => (w.length : ℤ) * z) hsum
    have hm := hminimal (t + i) hwrap
    simp only [prefixDiscrepancy, Nat.cast_add] at hm
    have hgoal : (i : ℤ) * (w.sum : ℤ) ≤
        (w.length : ℤ) * (((w.rotate t).take i).sum : ℤ) := by
      nlinarith [hmul]
    exact_mod_cast hgoal
  · let j := t + i - w.length
    have hjt : j ≤ t := by dsimp [j]; omega
    have hjn : j ≤ w.length := by omega
    have hjadd : j + w.length = t + i := by dsimp [j]; omega
    have htake : (w.rotate t).take i = w.drop t ++ w.take j := by
      rw [hrot, List.take_append]
      rw [List.take_of_length_le (l := w.drop t) (i := i) (by
        simp only [List.length_drop]; omega)]
      have he : i - (w.drop t).length = j := by
        simp only [List.length_drop]
        dsimp [j]
        omega
      rw [he, List.take_take, Nat.min_eq_left hjt]
    have hsplit := List.sum_take_add_sum_drop w t
    have hsumnat : ((w.rotate t).take i).sum + (w.take t).sum =
        w.sum + (w.take j).sum := by
      rw [htake, List.sum_append]
      omega
    have hsum : (((w.rotate t).take i).sum : ℤ) + ((w.take t).sum : ℤ) =
        (w.sum : ℤ) + ((w.take j).sum : ℤ) := by exact_mod_cast hsumnat
    have hmul := congrArg (fun z : ℤ => (w.length : ℤ) * z) hsum
    have hclock : (j : ℤ) + (w.length : ℤ) = (t : ℤ) + (i : ℤ) := by
      exact_mod_cast hjadd
    have hclockmul := congrArg (fun z : ℤ => z * (w.sum : ℤ)) hclock
    have hm := hminimal j hjn
    simp only [prefixDiscrepancy] at hm
    have hgoal : (i : ℤ) * (w.sum : ℤ) ≤
        (w.length : ℤ) * (((w.rotate t).take i).sum : ℤ) := by
      nlinarith [hmul, hclockmul]
    exact_mod_cast hgoal

/-- The non-strict clock range holds for every positive integral root. -/
theorem integral_sum_bounds (w : List ℕ) (hd : 0 < cycleDenominator w)
    (hi : (cycleRoot w).den = 1) : w.length ≤ w.sum ∧ w.sum ≤ 2 * w.length := by
  have hlo : w.length < w.sum := by
    by_contra! hs
    have htwo : (2 : ℕ) ^ w.sum ≤ 2 ^ w.length := Nat.pow_le_pow_right (by decide) hs
    have hthree : (2 : ℕ) ^ w.length ≤ 3 ^ w.length := Nat.pow_le_pow_left (by decide) _
    have hden : (3 : ℕ) ^ w.length < 2 ^ w.sum := by exact_mod_cast sub_pos.mp hd
    omega
  have hx := cycleValue_pos hd hi
  have hm := affineWord_mul_bound (affineWord_of_integral_root hd hi) hx
  have hpow : (2 : ℕ) ^ w.sum ≤ 4 ^ w.length := Nat.le_of_mul_le_mul_right hm hx
  have hs : w.sum ≤ 2 * w.length := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp
    simpa [pow_mul] using hpow
  exact ⟨hlo.le, hs⟩

/-- Actual closed word data, with its prefixes and centering recovered exactly. -/
theorem centered_data_of_word {k : ℕ} (w : List ℕ) (hlen : w.length = k + 1)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1)
    (hcenter : CenteredWord w) :
    ∃ C : CycleData k w.sum, C.state 0 = cycleValue w ∧
      C.exponent = (fun i => w.getD i 0) ∧
      (∀ i ≤ k + 1, C.cumulative i = (w.take i).sum) ∧
      (∀ i < k + 1, i * w.sum ≤ (k + 1) * C.cumulative i) := by
  obtain ⟨C, hstate, hexp⟩ := CycleData.of_affineWord hlen (cycleValue_pos hd hi)
    (affineWord_of_integral_root hd hi)
  refine ⟨C, hstate, hexp, ?_, ?_⟩
  · intro i hi
    exact C.cumulative_eq_take_sum hlen hexp hi
  · intro i hi
    rw [C.cumulative_eq_take_sum hlen hexp hi.le, ← hlen]
    exact hcenter i (by omega)

/-- Height bounds refer to literal prefix sums of the rooted word. -/
def WordHeightBound (w : List ℕ) (H : ℕ) : Prop :=
  ∀ i < w.length,
    (w.take i).sum - (i * w.sum + (w.length - 1)) / w.length ≤ H

theorem forcing_le_of_height_bound {k s H : ℕ} (C : CycleData k s)
    (hcop : Nat.Coprime s (k + 1))
    (hheight : ∀ r : Fin (k + 1), height C 0 ((phaseRank k s hcop).symm r).val ≤ H) :
    ∀ r : Fin (k + 1), forcing C hcop 0 r ≤ (2 : ℤ) ^ H := by
  intro r
  exact pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2) (hheight r)

theorem forcing_le_of_word_height_bound {k H : ℕ} (w : List ℕ)
    (C : CycleData k w.sum) (hlen : w.length = k + 1)
    (hexp : C.exponent = fun i => w.getD i 0)
    (hcop : Nat.Coprime w.sum (k + 1)) (hheight : WordHeightBound w H) :
    ∀ r : Fin (k + 1), forcing C hcop 0 r ≤ (2 : ℤ) ^ H := by
  apply forcing_le_of_height_bound C hcop
  intro r
  let i := (phaseRank k w.sum hcop).symm r
  change height C 0 i.val ≤ H
  rw [height, Nat.add_zero, C.cumulative_eq_take_sum hlen hexp i.isLt.le, clock_eq_div]
  have hh := hheight i.val (by simpa only [hlen] using i.isLt)
  simpa only [hlen, Nat.add_sub_cancel] using hh

theorem exists_centered_actual_data (w : List ℕ)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1)
    (hcop : Nat.Coprime w.length w.sum) :
    ∃ t k : ℕ, t < w.length ∧ w.length = k + 1 ∧
      ∃ C : CycleData k w.sum,
        C.state 0 = cycleValue (w.rotate t) ∧
        C.exponent = (fun i => (w.rotate t).getD i 0) ∧
        (∀ i ≤ k + 1, C.cumulative i = ((w.rotate t).take i).sum) ∧
        (∀ i < k + 1, i * w.sum ≤ (k + 1) * C.cumulative i) ∧
        Nat.Coprime w.sum (k + 1) ∧ k + 1 ≤ w.sum ∧ w.sum ≤ 2 * (k + 1) := by
  have hw : w ≠ [] := by
    intro he
    simp [he, cycleDenominator] at hd
  have hn : 0 < w.length := List.length_pos_iff.mpr hw
  obtain ⟨t, ht, hcenter⟩ := exists_centered_rotation w hw
  let k := w.length - 1
  have hlen : w.length = k + 1 := by dsimp [k]; omega
  have hlenrot : (w.rotate t).length = k + 1 := by simpa only [List.length_rotate] using hlen
  have hdrot : 0 < cycleDenominator (w.rotate t) := by rwa [cycleDenominator_list_rotate]
  have hirot : (cycleRoot (w.rotate t)).den = 1 := by
    rw [cycleRoot_den_list_rotate w t hd]
    exact hi
  have hsum : (w.rotate t).sum = w.sum := (List.rotate_perm w t).sum_eq
  have hdata : ∃ C : CycleData k w.sum,
      C.state 0 = cycleValue (w.rotate t) ∧
      C.exponent = (fun i => (w.rotate t).getD i 0) ∧
      (∀ i ≤ k + 1, C.cumulative i = ((w.rotate t).take i).sum) ∧
      (∀ i < k + 1, i * w.sum ≤ (k + 1) * C.cumulative i) := by
    have hh := centered_data_of_word (w.rotate t) hlenrot hdrot hirot hcenter
    rw [hsum] at hh
    exact hh
  obtain ⟨C, hstate, hexp, hcum, hc⟩ := hdata
  obtain ⟨hlo, hhi⟩ := integral_sum_bounds w hd hi
  refine ⟨t, k, ht, hlen, C, hstate, hexp, hcum, hc, ?_, ?_, ?_⟩
  · simpa only [hlen] using hcop.symm
  · simpa only [hlen] using hlo
  · simpa only [hlen] using hhi

#print axioms exists_centered_rotation
#print axioms integral_sum_bounds
#print axioms centered_data_of_word
#print axioms forcing_le_of_word_height_bound
#print axioms exists_centered_actual_data

end CollatzConjecture.HV10ActualBridge



namespace CollatzConjecture.GrowingRankSupport

open RankLift RankSign RankIntervals

/-- This analytic estimate is a hypothesis, never an imported axiom. -/
def LogarithmicLowerBound (c tau : ℝ) : Prop :=
  ∀ b d : ℕ, 0 < d →
    c / (d : ℝ) ^ tau ≤ |(b : ℝ) * Real.log 2 - (d : ℝ) * Real.log 3|

noncomputable def periodThreshold (c tau eps : ℝ) (M : ℕ) : ℕ :=
  GrowingDiscrepancyThresholds.threshold c (GrowingRankMargins.separationScale c tau)
    (GrowingRankMargins.logScale (GrowingRankMargins.theta tau eps))
    tau eps (GrowingRankMargins.theta tau eps) M

/-- All separation, block-size and height-budget margins are derived here.
Only the stated logarithmic estimate and actual slope bound remain as inputs. -/
theorem centered_growing_support
    {k s h L M width : ℕ} (C : CycleData k s)
    (hcop : Nat.Coprime s (k + 1))
    (hslo : k + 1 ≤ s) (hshi : s ≤ 2 * (k + 1))
    (hcenter : ∀ i < k + 1, i * s ≤ (k + 1) * C.cumulative i)
    {c tau eps : ℝ} (hc : 0 < c) (htau : 0 ≤ tau) (heps : 0 < eps)
    (hθ : 0 < GrowingRankMargins.theta tau eps)
    (hform : LogarithmicLowerBound c tau) (hM : tau + 2 ≤ (M : ℝ))
    (hperiod : periodThreshold c tau eps M ≤ k + 1)
    (hΛzero : 0 ≤ (s : ℝ) * Real.log 2 - ((k + 1 : ℕ) : ℝ) * Real.log 3)
    (hΛ : |(s : ℝ) * Real.log 2 - ((k + 1 : ℕ) : ℝ) * Real.log 3| ≤
      (1 + Real.log ((k + 1 : ℕ) : ℝ)) / 3)
    (hL : 0 < L) (hsize : (h : ℝ) + L ≤ ((k + 1 : ℕ) : ℝ) ^ eps)
    (hwidth : (width : ℝ) ≤ GrowingRankMargins.separationScale c tau / 4 *
      ((k + 1 : ℕ) : ℝ) ^ (1 - tau * eps))
    (hA : ∀ r, forcing C hcop 0 r ≤ (2 : ℤ) ^ h) :
    ∃ r, dyadicDifference (forcing C hcop 0) r ≠ 0 ∧
      r ∉ translates (predecessor k s) (initialInterval k width) L := by
  have hconditions := GrowingDiscrepancyThresholds.period_conditions_of_ge_threshold
    hc htau heps (show 0 < 1 - (tau + 1) * eps from hθ) M hperiod
  obtain ⟨hn, hMlarge, hthreshold, hshortperiod, hbudgetperiod, _⟩ := hconditions
  have hm2 : 2 ≤ M := by
    have hh : (2 : ℝ) ≤ M := by linarith
    exact_mod_cast hh
  have hm : 0 < h + M := by omega
  have hmbound : ((h + M : ℕ) : ℝ) ≤ 2 * ((k + 1 : ℕ) : ℝ) ^ eps := by
    have hMlarge' := hMlarge
    have hsize' := hsize
    push_cast at hMlarge' hsize' ⊢
    have hz : (0 : ℝ) ≤ L := by positivity
    linarith
  have hshort : h + M < k + 1 := by
    have hp : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) ^ eps := by positivity
    have hh : ((h + M : ℕ) : ℝ) < ((k + 1 : ℕ) : ℝ) := by linarith
    exact_mod_cast hh
  have hsep := GrowingRankMargins.modularSeparation_of_growth_conditions
    hn hc htau hθ hsize hMlarge hwidth hthreshold hΛ hform
  have hlower : c / ((k + 1 : ℕ) : ℝ) ^ tau ≤
      (s : ℝ) * Real.log 2 - ((k + 1 : ℕ) : ℝ) * Real.log 3 := by
    have hh := hform s (k + 1) (by omega)
    rwa [abs_of_nonneg hΛzero] at hh
  have hbudget : (((2 : ℤ) ^ h : ℤ) : ℝ) * ((k + 1 : ℕ) : ℝ) ^ tau ≤
      3 * c * ((k + 1 : ℕ) : ℝ) ^ (h + M - 1) := by
    exact_mod_cast GrowingRankBudget.height_budget hn hc htau hM hbudgetperiod
  have hstrict : ((2 : ℚ) ^ (h + M + 1) * (((2 : ℤ) ^ h : ℤ) : ℚ)) *
      ((4 / 3 : ℚ) ^ L - 1) < (3 : ℚ) ^ (h + M + h + L + 2) := by
    exact_mod_cast GrowingRankBudget.block_strict (h + M) h L
  obtain ⟨ω, hw, hω⟩ := GrowingRankBudget.exists_dyadic_root (k + 1) (by omega)
  exact HV10SharpSupport.exists_first_difference_outside_of_separation
    C hcop hslo hshi hcenter hL hm hshort hsep hA hstrict hw hω hlower hbudget

#print axioms centered_growing_support

end CollatzConjecture.GrowingRankSupport


namespace CollatzConjecture.GrowingRankSupport

noncomputable def canonicalWidth (c tau eps : ℝ) (n : ℕ) : ℕ :=
  ⌊GrowingRankMargins.separationScale c tau / 4 *
    (n : ℝ) ^ (1 - tau * eps)⌋₊

/-- The explicit threshold leaves positive heights, block lengths and widths.
This is parameter nonvacuity, not an existence claim for integral cycles. -/
theorem nonempty_parameters {n M : ℕ} {c tau eps : ℝ}
    (hc : 0 < c) (htau : 0 ≤ tau) (heps : 0 < eps)
    (hθ : 0 < GrowingRankMargins.theta tau eps)
    (hM : tau + 2 ≤ (M : ℝ)) (hperiod : periodThreshold c tau eps M ≤ n) :
    0 < canonicalWidth c tau eps n ∧
      ∃ h L : ℕ, 0 < h ∧ 0 < L ∧
        (h : ℝ) + L ≤ (n : ℝ) ^ eps ∧
        (canonicalWidth c tau eps n : ℝ) ≤ GrowingRankMargins.separationScale c tau / 4 *
          (n : ℝ) ^ (1 - tau * eps) := by
  have hconditions := GrowingDiscrepancyThresholds.period_conditions_of_ge_threshold
    hc htau heps (show 0 < 1 - (tau + 1) * eps from hθ) M hperiod
  obtain ⟨_, hMlarge, _, _, _, hW⟩ := hconditions
  have hw1 : 1 ≤ canonicalWidth c tau eps n := by
    exact (Nat.one_le_floor_iff _).mpr hW
  have hwle : (canonicalWidth c tau eps n : ℝ) ≤
      GrowingRankMargins.separationScale c tau / 4 * (n : ℝ) ^ (1 - tau * eps) :=
    Nat.floor_le (le_trans zero_le_one hW)
  have hm : (2 : ℝ) ≤ M := by linarith
  have hsmall : (1 : ℝ) + (1 : ℝ) ≤ (n : ℝ) ^ eps := by
    push_cast at hMlarge
    linarith
  exact ⟨by omega, 1, 1, by decide, by decide, by simpa using hsmall, hwle⟩

#print axioms nonempty_parameters

end CollatzConjecture.GrowingRankSupport


namespace CollatzConjecture.GrowingRankSupport

open RankLift RankSign RankIntervals HV10ActualBridge BinaryAlphabet

/-- An actual primitive integral word has a centered rotation whose first
forcing difference escapes every allowed growing family of rank intervals.
The logarithmic lower bound remains an explicit outside hypothesis. -/
theorem primitive_integral_growing_support
    (w : List ℕ) (hpos : ∀ a ∈ w, 0 < a)
    (hp : PrimitiveRotations w) (hd : 0 < cycleDenominator w)
    (hi : (cycleRoot w).den = 1) (hcop : Nat.Coprime w.length w.sum)
    {c tau eps : ℝ} (hc : 0 < c) (htau : 0 ≤ tau) (heps : 0 < eps)
    (hθ : 0 < GrowingRankMargins.theta tau eps)
    (hform : LogarithmicLowerBound c tau) {M : ℕ}
    (hM : tau + 2 ≤ (M : ℝ))
    (hperiod : periodThreshold c tau eps M ≤ w.length) :
    ∃ t k : ℕ, t < w.length ∧ w.length = k + 1 ∧
      ∃ hcop' : Nat.Coprime w.sum (k + 1),
        ∃ C : CycleData k w.sum,
          C.state 0 = cycleValue (w.rotate t) ∧
          C.exponent = (fun i => (w.rotate t).getD i 0) ∧
          (∀ i ≤ k + 1, C.cumulative i = ((w.rotate t).take i).sum) ∧
          (∀ i < k + 1, i * w.sum ≤ (k + 1) * C.cumulative i) ∧
          ∀ h L width : ℕ, 0 < L →
            (h : ℝ) + L ≤ (w.length : ℝ) ^ eps →
            (width : ℝ) ≤ GrowingRankMargins.separationScale c tau / 4 *
              (w.length : ℝ) ^ (1 - tau * eps) →
            WordHeightBound (w.rotate t) h →
            ∃ r, dyadicDifference (forcing C hcop' 0) r ≠ 0 ∧
              r ∉ translates (predecessor k w.sum) (initialInterval k width) L := by
  obtain ⟨t, k, ht, hlen, C, hstate, hexp, hcum, hcenter, hcop', hslo, hshi⟩ :=
    exists_centered_actual_data w hd hi hcop
  refine ⟨t, k, ht, hlen, hcop', C, hstate, hexp, hcum, hcenter, ?_⟩
  have hΛpos : 0 < (w.sum : ℝ) * Real.log 2 -
      ((k + 1 : ℕ) : ℝ) * Real.log 3 := by
    simpa only [hlen] using (CycleHarmonic.primitive_harmonic_bound w hpos hp hd hi).1
  have hΛ : |(w.sum : ℝ) * Real.log 2 -
      ((k + 1 : ℕ) : ℝ) * Real.log 3| ≤
      (1 + Real.log ((k + 1 : ℕ) : ℝ)) / 3 := by
    rw [abs_of_pos hΛpos]
    simpa only [hlen] using (CycleHarmonic.primitive_log_bound w hpos hp hd hi).le
  intro h L width hL hsize hwidth hheight
  have hA : ∀ r : Fin (k + 1), forcing C hcop' 0 r ≤ (2 : ℤ) ^ h := by
    apply forcing_le_of_height_bound C hcop'
    intro r
    let i := (phaseRank k w.sum hcop').symm r
    change height C 0 i.val ≤ h
    rw [height, Nat.add_zero, hcum i.val i.isLt.le, clock_eq_div]
    have hh := hheight i.val (by simpa only [List.length_rotate, hlen] using i.isLt)
    simpa only [List.length_rotate, (List.rotate_perm w t).sum_eq,
      hlen, Nat.add_sub_cancel] using hh
  exact centered_growing_support C hcop' hslo hshi hcenter hc htau heps hθ hform hM
    (by simpa only [hlen] using hperiod) hΛpos.le hΛ hL
    (by simpa only [hlen] using hsize) (by simpa only [hlen] using hwidth) hA

#print axioms primitive_integral_growing_support

end CollatzConjecture.GrowingRankSupport
