import Collatz.Community.Ledger.NinetyThreeMinima

/-!
# Actual-cycle resources without growth or rise tables

These two public adapters expose the initial least-height and finite-floor
period arguments needed by the current two-rise client. The first follows
the initial argument of Paper206Prefix; the second uses its author's exact
N103/H85/V109/W170 window proposal. The existing Hercher, logarithmic-form,
actual-cycle and finite-floor proofs retain their original credit.
No Growth, RiseRows or new analytic input is assumed. This supplies reusable
resources, not a new numerical minimum-count exclusion or a global proof.
-/
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 4096

namespace CollatzConjecture.RowFreeCycleResources
open Finset HeavyCyclic HercherFloor HercherThreeRise

theorem least_clock_le_345_of_at_most_169
    (w : List ℕ) [NeZero (heavy w).card] (ha : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1)
    (hne : cycleRoot w ≠ 1)
    (hupper : w.countP (fun a => decide (2 ≤ a)) ≤ 169) :
    ∃ s : Fin (heavy w).card, (∀ i, endpoint w s ≤ endpoint w i) ∧
      actualClock w s ≤ 345 := by
  classical
  have hm : (heavy w).card ≤ 169 := by rwa [card_heavy]
  have hmR : ((heavy w).card : ℝ) ≤ 169 := by exact_mod_cast hm
  have hk : 0 < w.length := by
    have hc := Nat.pos_of_ne_zero (NeZero.ne (heavy w).card)
    have hh := List.countP_le_length (p := fun a : ℕ => decide (2 ≤ a)) (l := w)
    rw [card_heavy] at hc
    omega
  have hsmall : w.length < 2^334 := by
    by_contra! hlarge
    have hh := ValleyAnalytic.valley_count_ge_375 w ha hd hi hne hlarge
    have hc := HeavyExponentDefect.valleyCount_le_heavy w ha
    omega
  let L : ℝ := (w.sum : ℝ)*Real.log 2-w.length*Real.log 3
  have hpos : 0 ≤ L := by
    dsimp only [L]
    rw [defect_eq_sum_cost w ha hd hi]
    exact sum_nonneg (fun i _ => actualCost_nonneg w hd i)
  have hbr := hsmall.trans_le (show 2^334 ≤ Logs23.qBr' by norm_num [Logs23.qBr'])
  have hlo := Logs23.bridge_value_thm.trans
    (Logs23.bridge_gap_thm w.length (w.sum : ℤ) hk hbr)
  simp only [Int.cast_natCast] at hlo
  change (1 : ℝ)/10^101 ≤ |L| at hlo
  rw [abs_of_nonneg hpos] at hlo
  obtain ⟨s,_,hsmin⟩ := Finset.exists_min_image Finset.univ (endpoint w) Finset.univ_nonempty
  have hs : ∀ i, endpoint w s ≤ endpoint w i := fun i => hsmin i (by simp)
  have hn : (0 : ℝ) < endpoint w s := by
    exact_mod_cast BinaryAlphabet.phaseHeight_pos w hd _
  have hmass := defect_le_min w ha hd hi s hs
  change L ≤ (heavy w).card/(endpoint w s : ℝ) at hmass
  have hmul := ((le_div_iff₀ hn).mp hmass).trans hmR
  have hscale : (1/10^101 : ℝ)*(endpoint w s : ℝ) ≤ 169 :=
    (mul_le_mul_of_nonneg_right hlo hn.le).trans hmul
  have hnupR : (endpoint w s : ℝ) ≤ 169*10^101 := by nlinarith
  have hnup : endpoint w s ≤ 169*10^101 := by exact_mod_cast hnupR
  refine ⟨s,hs,clock_le_nat w s (H:=345) ?_⟩
  calc
    endpoint w s+1 ≤ 169*10^101+1 := Nat.add_le_add_right hnup 1
    _ ≤ (2 : ℕ)^345 := by norm_num

theorem period_lower_of_at_most_103
    (verified : ∀ n : ℕ, 0 < n → n < 2^71 → ReachesOne n)
    (w : List ℕ) [NeZero (heavy w).card] (ha : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1)
    (hne : cycleRoot w ≠ 1)
    (hupper : w.countP (fun a => decide (2 ≤ a)) ≤ 103) :
    77692117359936589403 ≤ w.length := by
  have hm : (heavy w).card ≤ 103 := by rwa [card_heavy]
  have hk : 0 < w.length := by
    have hc := Nat.pos_of_ne_zero (NeZero.ne (heavy w).card)
    have hh := List.countP_le_length (p := fun a : ℕ => decide (2 ≤ a)) (l := w)
    rw [card_heavy] at hc
    omega
  let L : ℝ := (w.sum : ℝ)*Real.log 2-w.length*Real.log 3
  have hpos : 0 ≤ L := by
    dsimp only [L]
    rw [defect_eq_sum_cost w ha hd hi]
    exact sum_nonneg (fun i _ => actualCost_nonneg w hd i)
  have hv : CycleHeightGap.LowConverges (2^71-1) :=
    fun n hn hb => verified n hn (by omega)
  have hg0 := HeavyCyclic.defect_le_discrete_verified w ha hd hi hne
    (B:=2^71-1) (by norm_num) hv
  have hcR : (w.countP (fun a => decide (2 ≤ a)) : ℝ) ≤ 103 := by exact_mod_cast hupper
  have hg : L ≤ (globalCap (2^71-1) 103 : ℝ) := by
    refine hg0.trans ((mul_le_mul_of_nonneg_right hcR (by positivity)).trans_eq ?_)
    norm_num [globalCap]
  have k0 : 22803850947114245497 ≤ w.length := by
    apply rational_lattice_step 7354673373747273033 4640282259296926456
      36143248623210700400 22803850947114245497
      (38/10^21 : ℚ) (globalCap (2^71-1) 103)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by right; constructor <;> norm_num [deltaLo,deltaHi])
      (by norm_num [globalCap]) hk hpos hg
  have hw := actual_window_control w ha hd hi hne
    (B:=2^71-1) (N:=103) (by norm_num) hv hm
  have hcap := window_at_lower hw k0 85 109 170
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [geom,sum_range_succ])
  apply rational_lattice_step 79641170620168673833 50247984153525417450
    123139092617126647266 77692117359936589403
    ((228/10)/2^71 : ℚ) (windowCap (2^71-1) 103 85 109 170)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by left; constructor <;> norm_num [deltaLo,deltaHi])
    (by norm_num [windowCap,prefixCap]) hk hpos hcap

#print axioms least_clock_le_345_of_at_most_169
#print axioms period_lower_of_at_most_103
end CollatzConjecture.RowFreeCycleResources
