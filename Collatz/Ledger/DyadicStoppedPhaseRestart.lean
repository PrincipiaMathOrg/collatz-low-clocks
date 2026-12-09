import Collatz.Ledger.FullDyadicEndpointError
import Collatz.Ledger.ShortcutDrift
import Collatz.Ledger.SideLagCorrection
import Collatz.Ledger.SmallFrequencyPhaseVariance

/-! # Restarting the stopped phase at a complete dyadic clock -/

namespace CollatzConjecture.SmallFrequencyPhaseVariance

open Finset Function

private def ordinaryBlock (n : ℕ) : ℕ := if Even n then 1 else 2

private theorem ordinaryBlock_endpoint (n : ℕ) :
    collatzStep^[ordinaryBlock n] n = shortcutStep n := by
  by_cases he : Even n
  · simp [ordinaryBlock, collatzStep, shortcutStep, he]
  · have hi : Even (3 * n + 1) := by
      rw [Nat.even_iff] at he ⊢
      omega
    simp [ordinaryBlock, show (2 : ℕ) = 1 + 1 by decide,
      collatzStep, shortcutStep, he, hi]

private theorem ordinaryBlock_correction (n : ℕ) :
    prefixCorrection n (ordinaryBlock n) = shortcutLogCorrection n := by
  by_cases he : Even n
  · simp [ordinaryBlock, prefixCorrection, he]
  · have hi : Even (3 * n + 1) := by
      rw [Nat.even_iff] at he ⊢
      omega
    simp [ordinaryBlock, prefixCorrection, he, hi, collatzStep, shortcutLogCorrection,
      show (2 : ℕ) = 1 + 1 by decide, Finset.sum_range_succ]

private theorem ordinaryClock_next (k n : ℕ) :
    k + 1 + shortcutOddCount (k+1) n =
      (k + shortcutOddCount k (shortcutStep n)) + ordinaryBlock n := by
  rw [shortcutOddCount]
  by_cases he : Even n <;> simp [ordinaryBlock, he] <;> omega

theorem ordinaryClock_eq_shortcut (k n : ℕ) :
    collatzStep^[k + shortcutOddCount k n] n = shortcutStep^[k] n := by
  induction k generalizing n with
  | zero => simp [shortcutOddCount]
  | succ k ih =>
    rw [ordinaryClock_next, iterate_add_apply, ordinaryBlock_endpoint, ih, iterate_succ_apply]

theorem ordinaryClock_correction_eq_shortcut (k n : ℕ) :
    prefixCorrection n (k + shortcutOddCount k n) =
      ∑ j ∈ range k, shortcutLogCorrection (shortcutStep^[j] n) := by
  induction k generalizing n with
  | zero => simp [shortcutOddCount, prefixCorrection]
  | succ k ih =>
    rw [ordinaryClock_next, Nat.add_comm, Finset.sum_range_succ']
    simp only [iterate_zero_apply, iterate_succ_apply]
    have hsplit : prefixCorrection n (ordinaryBlock n + (k + shortcutOddCount k (shortcutStep n))) =
        prefixCorrection n (ordinaryBlock n) +
          prefixCorrection (shortcutStep n) (k + shortcutOddCount k (shortcutStep n)) := by
      unfold prefixCorrection
      rw [Finset.sum_range_add]
      congr 1
      apply sum_congr rfl
      intro j _
      rw [Nat.add_comm (ordinaryBlock n) j, iterate_add_apply, ordinaryBlock_endpoint]
    rw [hsplit, ordinaryBlock_correction, ih, add_comm]

theorem ordinaryClock_correction_eq_log_endpoint {n : ℕ} (hn : 0 < n) (k : ℕ) :
    prefixCorrection n (k + shortcutOddCount k n) =
      Real.log (1 + shortcutNormalizedEndpointError k n / ((n : ℝ)/(2 : ℝ)^k)) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hx : (0 : ℝ) < shortcutStep^[k] n := by
    rw [← ordinaryClock_eq_shortcut]
    exact_mod_cast iterate_collatzStep_pos hn (k + shortcutOddCount k n)
  have hid : 1 + shortcutNormalizedEndpointError k n / ((n : ℝ)/(2 : ℝ)^k) =
      ((shortcutStep^[k] n : ℝ)/(3 : ℝ)^shortcutOddCount k n) / ((n : ℝ)/(2 : ℝ)^k) := by
    rw [shortcutNormalizedEndpointError_eq]
    field_simp
    ring
  rw [hid, Real.log_div (by positivity) (by positivity),
    Real.log_div hx.ne' (by positivity), Real.log_div hnR.ne' (by positivity),
    Real.log_pow, Real.log_pow, ordinaryClock_correction_eq_shortcut]
  have h := log_shortcutIterate_eq_parityDrift_add_correction hn k
  simp only [shortcutParityDrift, shortcutSlope_eq_three_pow, Nat.cast_pow,
    Nat.cast_ofNat, Real.log_pow] at h
  linarith

theorem ordinaryClock_correction_le_normalizedError {n k : ℕ} {η : ℝ}
    (hη : 0 < η) (hs : η ≤ (n : ℝ)/(2 : ℝ)^k) :
    prefixCorrection n (k + shortcutOddCount k n) ≤ shortcutNormalizedEndpointError k n/η := by
  have hn : 0 < n := by
    by_contra! hz
    have : n = 0 := by omega
    simp [this] at hs
    linarith
  have hd := shortcutNormalizedEndpointError_nonneg k n
  have hx := hη.trans_le hs
  rw [ordinaryClock_correction_eq_log_endpoint hn]
  have hl := Real.log_le_sub_one_of_pos (show
      0 < 1 + shortcutNormalizedEndpointError k n / ((n : ℝ)/(2 : ℝ)^k) by positivity)
  calc
    _ ≤ shortcutNormalizedEndpointError k n / ((n : ℝ)/(2 : ℝ)^k) := by linarith
    _ ≤ _ := div_le_div_of_nonneg_left hd hη hs

/-- Bounded source weights may depend on the entire orbit. The restriction
keeps the clock before each selected first minimum and keeps its source
away from the bottom of the dyadic block. -/
theorem weighted_dyadic_stoppedSine_restart_le (k : ℕ) (S : Finset ℕ)
    (hS : S ⊆ range (2^k)) (w : ℕ → ℝ) {η t W : ℝ}
    (hη : 0 < η) (ht : 0 < t) (hW : 0 ≤ W) (hw : ∀ i ∈ S, |w (i+1)| ≤ W)
    (hs : ∀ i ∈ S, η ≤ ((i+1 : ℕ) : ℝ)/(2 : ℝ)^k)
    (hc : ∀ i ∈ S, k + shortcutOddCount k (i+1) ≤ firstMinimumClock (i+1)) :
    |∑ i ∈ S, w (i+1) * (normalizedSine t (actualStoppedPhase (i+1)) -
      normalizedSine t (actualStoppedPhase (shortcutStep^[k] (i+1))))| / (2 : ℝ)^k ≤
        (W/η) * (((2/3 : ℝ)^k - (1/2 : ℝ)^k)/2) := by
  let g (n : ℕ) := normalizedSine t (actualStoppedPhase n) -
    normalizedSine t (actualStoppedPhase (shortcutStep^[k] n))
  have hg (i : ℕ) (hi : i ∈ S) : |g (i+1)| ≤ shortcutNormalizedEndpointError k (i+1)/η := by
    have h := normalizedSine_stopped_restart ht (hc i hi)
    rw [ordinaryClock_eq_shortcut] at h
    exact h.trans (ordinaryClock_correction_le_normalizedError hη (hs i hi))
  have hsum : |∑ i ∈ S, w (i+1) * g (i+1)| ≤
      (W/η) * (((4/3 : ℝ)^k - 1)/2) := calc
    _ ≤ ∑ i ∈ S, |w (i+1) * g (i+1)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ S, (W/η) * shortcutNormalizedEndpointError k (i+1) := by
      apply sum_le_sum
      intro i hi
      rw [abs_mul]
      calc
        _ ≤ W * (shortcutNormalizedEndpointError k (i+1)/η) :=
          mul_le_mul (hw i hi) (hg i hi) (abs_nonneg _) hW
        _ = _ := by ring
    _ ≤ ∑ i ∈ range (2^k), (W/η) * shortcutNormalizedEndpointError k (i+1) :=
      sum_le_sum_of_subset_of_nonneg hS fun i _ _ =>
        mul_nonneg (div_nonneg hW hη.le) (shortcutNormalizedEndpointError_nonneg _ _)
    _ = _ := by rw [← mul_sum, shortcut_fullDyadic_normalizedEndpointError_sum]
  change |∑ i ∈ S, w (i+1) * g (i+1)| / (2 : ℝ)^k ≤ _
  calc
    _ ≤ ((W/η) * (((4/3 : ℝ)^k - 1)/2)) / (2 : ℝ)^k :=
      div_le_div_of_nonneg_right hsum (by positivity)
    _ = _ := by
      have h₂ : (2/3 : ℝ)^k = (4/3 : ℝ)^k / (2 : ℝ)^k := by
        rw [← div_pow]
        norm_num
      have h₁ : (1/2 : ℝ)^k = 1 / (2 : ℝ)^k := by rw [div_pow, one_pow]
      rw [h₂, h₁]
      ring

/-- A low ordinary visit by the corresponding clock has a shortcut visit
at least as low. Inside an odd block the added state is larger than its input. -/
theorem earlyOrdinaryLowHit_exists_shortcut {n k i R : ℕ}
    (hi : i ≤ k + shortcutOddCount k n) (hl : collatzStep^[i] n ≤ R) :
    ∃ j ≤ k, shortcutStep^[j] n ≤ R := by
  induction k generalizing n i with
  | zero =>
    simp only [shortcutOddCount, Nat.zero_add, Nat.le_zero] at hi
    subst i
    exact ⟨0, le_rfl, hl⟩
  | succ k ih =>
    rw [ordinaryClock_next] at hi
    by_cases hb : ordinaryBlock n ≤ i
    · have hrem : i - ordinaryBlock n ≤ k + shortcutOddCount k (shortcutStep n) := by omega
      rw [← Nat.sub_add_cancel hb, iterate_add_apply, ordinaryBlock_endpoint] at hl
      obtain ⟨j, hj, hlow⟩ := ih hrem hl
      exact ⟨j+1, Nat.succ_le_succ hj, by rwa [iterate_succ_apply]⟩
    · refine ⟨0, Nat.zero_le _, ?_⟩
      simp only [iterate_zero_apply]
      by_cases he : Even n
      · have hzero : i = 0 := by simp [ordinaryBlock, he] at hb; omega
        simpa [hzero] using hl
      · have hm : i = 0 ∨ i = 1 := by simp [ordinaryBlock, he] at hb; omega
        rcases hm with hzero | hone
        · simpa [hzero] using hl
        · have h := hl
          simp [hone, collatzStep, he] at h
          omega

theorem dyadic_earlyLowHit_oddCount_le {k n j R B C : ℕ} {η : ℝ}
    (hη : 0 < η) (hs : η ≤ (n : ℝ)/(2 : ℝ)^k) (hj : j ≤ k)
    (hl : shortcutStep^[j] n ≤ R) (hB : (R : ℝ) < η * 2^(B+1))
    (hC : (R : ℝ) < η * 3^(C+1)) : shortcutOddCount k n ≤ B+C := by
  have hD := shortcutNormalizedEndpointError_nonneg j n
  rw [shortcutNormalizedEndpointError_eq] at hD
  have hb : (n : ℝ)/(2 : ℝ)^j * (3 : ℝ)^shortcutOddCount j n ≤ (shortcutStep^[j] n : ℝ) :=
    (le_div_iff₀ (by positivity)).mp (sub_nonneg.mp hD)
  have hp : (2 : ℝ)^k = (2 : ℝ)^j * 2^(k-j) := by
    rw [← pow_add, Nat.add_sub_of_le hj]
  have hmul : (n : ℝ)/(2 : ℝ)^j = ((n : ℝ)/(2 : ℝ)^k) * 2^(k-j) := by
    rw [hp]
    field_simp
  rw [hmul] at hb
  have hlR : (shortcutStep^[j] n : ℝ) ≤ (R : ℝ) := by exact_mod_cast hl
  have hprod := (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ (2 : ℝ)^(k-j)))
    (by positivity : 0 ≤ (3 : ℝ)^shortcutOddCount j n)).trans (hb.trans hlR)
  have h2 : (1 : ℝ) ≤ 2^(k-j) := one_le_pow₀ (by norm_num)
  have h3 : (1 : ℝ) ≤ 3^shortcutOddCount j n := one_le_pow₀ (by norm_num)
  have hd : k-j ≤ B := by
    by_contra! hh
    have he : (2 : ℝ)^(B+1) ≤ 2^(k-j) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h₁ := mul_le_mul_of_nonneg_left he hη.le
    have h₂ := le_mul_of_one_le_right (by positivity : 0 ≤ η * (2 : ℝ)^(k-j)) h3
    exact (not_lt_of_ge ((h₁.trans h₂).trans hprod)) hB
  have hoe : shortcutOddCount j n ≤ C := by
    by_contra! hh
    have he : (3 : ℝ)^(C+1) ≤ 3^shortcutOddCount j n := pow_le_pow_right₀ (by norm_num) (by omega)
    have h₁ := mul_le_mul_of_nonneg_left he hη.le
    have h₂ := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hη.le h2)
      (by positivity : 0 ≤ (3 : ℝ)^shortcutOddCount j n)
    exact (not_lt_of_ge ((h₁.trans h₂).trans hprod)) hC
  rw [← Nat.add_sub_of_le hj, shortcutOddCount_add]
  have hbnd := shortcutOddCount_le (k-j) (shortcutStep^[j] n)
  omega

/-- On macroscopic sources, a fixed low ordinary hit by the dyadic
clock costs an exponentially small part of the full block. -/
theorem dyadic_earlyOrdinaryLowHit_fraction_le (k R B C : ℕ) (S : Finset ℕ)
    (hS : S ⊆ range (2^k)) {η : ℝ} (hη : 0 < η)
    (hB : (R : ℝ) < η * 2^(B+1)) (hC : (R : ℝ) < η * 3^(C+1))
    (hs : ∀ i ∈ S, η ≤ ((i+1 : ℕ) : ℝ)/(2 : ℝ)^k)
    (hh : ∀ i ∈ S, ∃ j ≤ k + shortcutOddCount k (i+1), collatzStep^[j] (i+1) ≤ R) :
    (S.card : ℝ)/(2 : ℝ)^k ≤ (3 : ℝ)^(B+C) * (2/3 : ℝ)^k := by
  have hsum : (S.card : ℝ) ≤ (3 : ℝ)^(B+C) * (4/3 : ℝ)^k := calc
    _ = ∑ i ∈ S, (1 : ℝ) := by simp
    _ ≤ ∑ i ∈ S, (3 : ℝ)^(B+C) * (1/(3 : ℝ)^shortcutOddCount k (i+1)) := by
      apply sum_le_sum
      intro i hi
      obtain ⟨j, hj, hlow⟩ := hh i hi
      obtain ⟨l, hl, hlow'⟩ := earlyOrdinaryLowHit_exists_shortcut hj hlow
      have hodds := dyadic_earlyLowHit_oddCount_le hη (hs i hi) hl hlow' hB hC
      rw [mul_one_div]
      exact (one_le_div (by positivity)).2 (pow_le_pow_right₀ (by norm_num) hodds)
    _ ≤ ∑ i ∈ range (2^k), (3 : ℝ)^(B+C) * (1/(3 : ℝ)^shortcutOddCount k (i+1)) :=
      sum_le_sum_of_subset_of_nonneg hS (by intros; positivity)
    _ = _ := by rw [← mul_sum, shortcut_fullDyadic_invThreeCount_sum]
  calc
    _ ≤ ((3 : ℝ)^(B+C) * (4/3 : ℝ)^k)/(2 : ℝ)^k :=
      div_le_div_of_nonneg_right hsum (by positivity)
    _ = _ := by
      rw [mul_div_assoc, ← div_pow]
      norm_num

/-- The early exceptions can be included at an explicit cost. The true
minimum on the source cohort is assumed to be bounded by a fixed `R`. -/
theorem weighted_dyadic_stoppedSine_restart_lowMin_le (k R B C : ℕ) (S : Finset ℕ)
    (hS : S ⊆ range (2^k)) (w : ℕ → ℝ) {η t W : ℝ}
    (hη : 0 < η) (ht : 0 < t) (hW : 0 ≤ W) (hw : ∀ i ∈ S, |w (i+1)| ≤ W)
    (hB : (R : ℝ) < η * 2^(B+1)) (hC : (R : ℝ) < η * 3^(C+1))
    (hs : ∀ i ∈ S, η ≤ ((i+1 : ℕ) : ℝ)/(2 : ℝ)^k)
    (hmin : ∀ i ∈ S, JointPhasePredecessorCriterion.orbitMinimum (i+1) ≤ R) :
    |∑ i ∈ S, w (i+1) * (normalizedSine t (actualStoppedPhase (i+1)) -
      normalizedSine t (actualStoppedPhase (shortcutStep^[k] (i+1))))| / (2 : ℝ)^k ≤
        (W/η) * (((2/3 : ℝ)^k - (1/2 : ℝ)^k)/2) +
          (2*W/t) * ((3 : ℝ)^(B+C) * (2/3 : ℝ)^k) := by
  classical
  let P (i : ℕ) := k + shortcutOddCount k (i+1) ≤ firstMinimumClock (i+1)
  let G := S.filter P
  let E := S.filter fun i => ¬P i
  let f (n : ℕ) := normalizedSine t (actualStoppedPhase n)
  let g (i : ℕ) := w (i+1) * (f (i+1) - f (shortcutStep^[k] (i+1)))
  have hsG : G ⊆ S := filter_subset _ _
  have hsE : E ⊆ S := filter_subset _ _
  have hgood := weighted_dyadic_stoppedSine_restart_le k G (hsG.trans hS) w hη ht hW
    (fun i hi => hw i (hsG hi)) (fun i hi => hs i (hsG hi))
    (fun i hi => (mem_filter.mp hi).2)
  have hbad := dyadic_earlyOrdinaryLowHit_fraction_le k R B C E (hsE.trans hS) hη hB hC
    (fun i hi => hs i (hsE hi)) (fun i hi => by
      have hb : ¬P i := (mem_filter.mp hi).2
      have hj : firstMinimumClock (i+1) ≤ k + shortcutOddCount k (i+1) := le_of_lt (lt_of_not_ge hb)
      refine ⟨firstMinimumClock (i+1), hj, ?_⟩
      rw [firstMinimumClock_spec]
      exact hmin i (hsE hi))
  have hf (n : ℕ) : |f n| ≤ 1/t := by
    unfold f normalizedSine
    rw [abs_div, abs_of_pos ht]
    exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) ht.le
  have hg (i : ℕ) (hi : i ∈ E) : |g i| ≤ 2*W/t := by
    have hdiff : |f (i+1) - f (shortcutStep^[k] (i+1))| ≤ 2/t := calc
      _ ≤ |f (i+1)| + |f (shortcutStep^[k] (i+1))| := by
        simpa using abs_sub_le (f (i+1)) 0 (f (shortcutStep^[k] (i+1)))
      _ ≤ 1/t + 1/t := add_le_add (hf (i+1)) (hf (shortcutStep^[k] (i+1)))
      _ = _ := by ring
    unfold g
    rw [abs_mul]
    calc
      _ ≤ W*(2/t) := mul_le_mul (hw i (hsE hi)) hdiff (abs_nonneg _) hW
      _ = _ := by ring
  have hsum : |∑ i ∈ E, g i| ≤ (2*W/t) * (E.card : ℝ) := calc
    _ ≤ ∑ i ∈ E, |g i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ E, 2*W/t := sum_le_sum hg
    _ = _ := by simp [mul_comm]
  have hsample : |∑ i ∈ E, g i| / (2 : ℝ)^k ≤ (2*W/t) * ((3 : ℝ)^(B+C) * (2/3 : ℝ)^k) :=
    (div_le_div_of_nonneg_right hsum (by positivity)).trans
      (by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hbad (by positivity))
  change |∑ i ∈ S, g i| / (2 : ℝ)^k ≤ _
  rw [← Finset.sum_filter_add_sum_filter_not S P g]
  change |(∑ i ∈ G, g i) + ∑ i ∈ E, g i| / (2 : ℝ)^k ≤ _
  exact (div_le_div_of_nonneg_right (abs_add_le _ _) (by positivity)).trans
    (by rw [add_div]; exact add_le_add hgood hsample)

/-- At a counted merger before either minimum, the affine error cancels
from the stopped phase comparison. A rounded homogeneous endpoint leaves
only the logarithm of its rounding ratio. -/
theorem stoppedPhase_eq_of_counted_endpoint_replacement {m n b s : ℕ} (hn : 0 < n) (hb : 0 < b)
    (hpre : m + shortcutOddCount m n ≤ firstMinimumClock n)
    (haMin : s + shortcutOddCount s (shortcutStep^[m] n) ≤ firstMinimumClock (shortcutStep^[m] n))
    (hbMin : s + shortcutOddCount s b ≤ firstMinimumClock b)
    (hmerge : shortcutStep^[s] (shortcutStep^[m] n) = shortcutStep^[s] b)
    (hcount : shortcutOddCount s (shortcutStep^[m] n) = shortcutOddCount s b) :
    actualStoppedPhase n = actualStoppedPhase b -
      Real.log (((3 : ℝ)^shortcutOddCount m n * (n : ℝ)/(2 : ℝ)^m)/(b : ℝ)) := by
  let a := shortcutStep^[m] n
  let H : ℝ := (3 : ℝ)^shortcutOddCount m n * (n : ℝ)/(2 : ℝ)^m
  change s + shortcutOddCount s a ≤ firstMinimumClock a at haMin
  change shortcutStep^[s] a = shortcutStep^[s] b at hmerge
  change shortcutOddCount s a = shortcutOddCount s b at hcount
  have ha : 0 < a := by
    dsimp [a]
    rw [← ordinaryClock_eq_shortcut]
    exact iterate_collatzStep_pos hn _
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hH : 0 < H := by dsimp [H]; positivity
  have restart {x k : ℕ} (hk : k ≤ firstMinimumClock x) :
      actualStoppedPhase x = prefixCorrection x k + actualStoppedPhase (collatzStep^[k] x) := by
    unfold actualStoppedPhase
    rw [actualStoppedCorrection_restart hk, orbitMinimum_restart hk]
    ring
  have hae := restart haMin
  have hbe := restart hbMin
  rw [ordinaryClock_eq_shortcut, ordinaryClock_correction_eq_shortcut, hmerge] at hae
  rw [ordinaryClock_eq_shortcut, ordinaryClock_correction_eq_shortcut] at hbe
  have hshear := shortcut_log_ratio_eq_prefixCorrection_sub_of_equal_lag ha hb hmerge hcount
  unfold shortcutPrefixCorrection at hshear
  have htail : actualStoppedPhase a - actualStoppedPhase b = Real.log ((b : ℝ)/(a : ℝ)) := by
    linarith only [hae, hbe, hshear]
  have hprefix := restart hpre
  rw [ordinaryClock_eq_shortcut, ordinaryClock_correction_eq_log_endpoint hn] at hprefix
  have hratio : 1 + shortcutNormalizedEndpointError m n / ((n : ℝ)/(2 : ℝ)^m) = (a : ℝ)/H := by
    rw [shortcutNormalizedEndpointError_eq]
    dsimp [a, H]
    field_simp
    ring
  rw [hratio, Real.log_div haR.ne' hH.ne'] at hprefix
  rw [Real.log_div hbR.ne' haR.ne'] at htail
  change actualStoppedPhase n = actualStoppedPhase b - Real.log (H/(b : ℝ))
  rw [Real.log_div hH.ne' hbR.ne']
  change actualStoppedPhase n = Real.log (a : ℝ) - Real.log H + actualStoppedPhase a at hprefix
  linarith only [hprefix, htail]

#print axioms ordinaryClock_eq_shortcut
#print axioms ordinaryClock_correction_eq_shortcut
#print axioms ordinaryClock_correction_eq_log_endpoint
#print axioms ordinaryClock_correction_le_normalizedError
#print axioms weighted_dyadic_stoppedSine_restart_le
#print axioms earlyOrdinaryLowHit_exists_shortcut
#print axioms dyadic_earlyLowHit_oddCount_le
#print axioms dyadic_earlyOrdinaryLowHit_fraction_le
#print axioms weighted_dyadic_stoppedSine_restart_lowMin_le
#print axioms stoppedPhase_eq_of_counted_endpoint_replacement

end CollatzConjecture.SmallFrequencyPhaseVariance
