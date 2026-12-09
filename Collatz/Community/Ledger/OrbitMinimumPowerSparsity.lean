import Collatz.Community.Ledger.QuantitativeOrbitSparsity
import Collatz.Ledger.FourfoldSideScarcity

/-!
# An explicit all-cutoff power bound for ordinary orbit minima

This is an unconditional estimate for a finite set of values which are least
on their own actual ordinary Collatz orbits. The exact 233-step moment and
147-odd threshold improve the previously available finite parity-tail bound.
-/

namespace CollatzConjecture.OrbitMinimumPowerSparsity

open Function Finset
open QuantitativeOrbitSparsity

set_option maxRecDepth 10000
set_option maxHeartbeats 20000000

private theorem large_moment :
    (1 + (147 / 86 : ℝ)) ^ 233 ≤
      2 ^ 233 * (1 / 3216 : ℝ) * (147 / 86 : ℝ) ^ 147 := by
  norm_num

private theorem large_root : (2 : ℝ) ^ 233 * (1 / 3216 : ℝ) ^ 20 ≤ 1 := by
  norm_num

private theorem large_drift : (3 : ℝ) ^ 147 / 2 ^ 233 ≤ 255 / 256 := by
  norm_num

private theorem large_absorption :
    (257 : ℝ) * ((3 / 2 : ℝ) ^ 233) ≤ (2 : ℝ) ^ 233 * (1 / 3216 : ℝ) := by
  norm_num

/-- The optimized exact parity tail, with arbitrary cutoff. -/
theorem large_oddCount_card (m N : ℕ) :
    ((((range N).filter fun n => 147 * m < shortcutOddCount (233 * m) n).card : ℕ) : ℝ) ≤
      ((N : ℝ) + 2 ^ (233 * m)) * (1 / 3216 : ℝ) ^ m := by
  apply oddCount_card_le (233 * m) (147 * m) N (147 / 86) ((1 / 3216) ^ m)
    (by norm_num) (by positivity)
  calc
    _ = ((1 + (147 / 86 : ℝ)) ^ 233) ^ m := by rw [pow_mul]
    _ ≤ ((2 : ℝ) ^ 233 * (1 / 3216) * (147 / 86) ^ 147) ^ m :=
      pow_le_pow_left₀ (by positivity) large_moment m
    _ = _ := by simp only [mul_pow, ← pow_mul]

/-- A least orbit state with a low odd count must lie in the affine remainder. -/
theorem low_count_minimum_bound {m n : ℕ} (hm : 0 < m)
    (hmin : ∀ t, n ≤ collatzStep^[t] n)
    (hc : shortcutOddCount (233 * m) n ≤ 147 * m) :
    (n : ℝ) ≤ 256 * ((3 / 2 : ℝ) ^ 233) ^ m := by
  obtain ⟨j, hj⟩ := exists_collatzIterate_eq_shortcutIterate (233 * m) n
  have hn : (n : ℝ) ≤ shortcutStep^[233 * m] n := by
    exact_mod_cast (hj ▸ hmin j)
  have hb := low_count_iterate_bound (233 * m) (147 * m) n hc
  have hb' : (n : ℝ) + 1 ≤
      ((3 : ℝ) ^ 147 / 2 ^ 233) ^ m * n + ((3 / 2 : ℝ) ^ 233) ^ m := by
    calc
      _ ≤ (shortcutStep^[233 * m] n : ℝ) + 1 := by linarith
      _ ≤ _ := by
        convert hb using 1 <;>
          simp only [pow_mul, div_pow]
  have hs : ((3 : ℝ) ^ 147 / 2 ^ 233) ^ m ≤ 255 / 256 := by
    calc
      _ ≤ (255 / 256 : ℝ) ^ m := pow_le_pow_left₀ (by positivity) large_drift m
      _ ≤ (255 / 256 : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
      _ = _ := pow_one _
  have hmul := mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  linarith only [hb', hmul]

/-- A finite-block estimate for arbitrary finite sets of actual orbit minima. -/
theorem minimum_set_card_le_block {M m : ℕ} (hm : 0 < m)
    (S : Finset ℕ) (hle : ∀ n ∈ S, n ≤ M)
    (hmin : ∀ n ∈ S, ∀ t, n ≤ collatzStep^[t] n) :
    (S.card : ℝ) ≤ 256 * ((3 / 2 : ℝ) ^ 233) ^ m + 1 +
      ((M : ℝ) + 1 + 2 ^ (233 * m)) * (1 / 3216 : ℝ) ^ m := by
  classical
  let P := fun n => 147 * m < shortcutOddCount (233 * m) n
  let Bad := S.filter P
  let Good := S.filter (fun n => ¬P n)
  have hbad : (Bad.card : ℝ) ≤
      ((M : ℝ) + 1 + 2 ^ (233 * m)) * (1 / 3216 : ℝ) ^ m := by
    have hcard : Bad.card ≤ ((range (M + 1)).filter P).card := by
      apply card_le_card
      intro n hn
      obtain ⟨hnS, hnP⟩ := mem_filter.mp hn
      exact mem_filter.mpr ⟨mem_range.mpr (by have := hle n hnS; omega), hnP⟩
    have htail := large_oddCount_card m (M + 1)
    exact (Nat.cast_le.mpr hcard).trans (by
      simpa only [P, Nat.cast_add, Nat.cast_one] using htail)
  let V := 256 * ((3 / 2 : ℝ) ^ 233) ^ m
  have hgood : (Good.card : ℝ) ≤ V + 1 := by
    have hcard : Good.card ≤ (range (⌊V⌋₊ + 1)).card := by
      apply card_le_card
      intro n hn
      obtain ⟨hnS, hnP⟩ := mem_filter.mp hn
      have hv : (n : ℝ) ≤ V := low_count_minimum_bound hm (hmin n hnS)
        (Nat.le_of_not_gt hnP)
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hv))
    rw [card_range] at hcard
    have hh : (Good.card : ℝ) ≤ (⌊V⌋₊ : ℝ) + 1 := by exact_mod_cast hcard
    have hf := Nat.floor_le (show 0 ≤ V by dsimp only [V]; positivity)
    linarith only [hh, hf]
  have hparts : (Bad.card : ℝ) + Good.card = S.card := by
    exact_mod_cast (card_filter_add_card_filter_not (s := S) P)
  change (S.card : ℝ) ≤ V + 1 + _
  linarith only [hbad, hgood, hparts]

/-- An unconditional all-cutoff bound, with no exceptional-population or
landing-law input. The set may include zero; only the cutoff is positive. -/
theorem minimum_set_card_le_power {M : ℕ} (hM : 0 < M)
    (S : Finset ℕ) (hle : ∀ n ∈ S, n ≤ M)
    (hmin : ∀ n ∈ S, ∀ t, n ≤ collatzStep^[t] n) :
    (S.card : ℝ) ≤ 16384 * (M : ℝ) ^ (19 / 20 : ℝ) := by
  let m := Nat.log (2 ^ 233) M
  have hscale : (2 ^ 233) ^ m ≤ M := Nat.pow_log_le_self _ hM.ne'
  have hupper : M < (2 ^ 233) ^ (m + 1) :=
    Nat.lt_pow_succ_log_self (by norm_num) M
  have hfinite : (S.card : ℝ) ≤ 4 * M * (1 / 3216 : ℝ) ^ m := by
    by_cases hm : m = 0
    · have hcard : S.card ≤ M + 1 := by
        apply (card_le_card (t := range (M + 1)) ?_).trans_eq (card_range _)
        intro n hn
        exact mem_range.mpr (by have := hle n hn; omega)
      have hc : (S.card : ℝ) ≤ (M : ℝ) + 1 := by exact_mod_cast hcard
      have h1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
      simpa only [hm, pow_zero, mul_one] using (show (S.card : ℝ) ≤ 4 * M by linarith)
    · have hmpos : 0 < m := by omega
      have hb := minimum_set_card_le_block hmpos S hle hmin
      have hbase : ((2 : ℝ) ^ 233) ^ m ≤ M := by exact_mod_cast hscale
      have hApow : (1 : ℝ) ≤ ((3 / 2 : ℝ) ^ 233) ^ m := by
        apply one_le_pow₀
        apply one_le_pow₀
        norm_num
      have habs : (257 : ℝ) * ((3 / 2 : ℝ) ^ 233) ^ m ≤
          ((2 : ℝ) ^ 233 * (1 / 3216 : ℝ)) ^ m := by
        calc
          _ ≤ (257 : ℝ) ^ m * ((3 / 2 : ℝ) ^ 233) ^ m := by
            gcongr
            simpa only [pow_one] using
              (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 257) hmpos)
          _ = (257 * ((3 / 2 : ℝ) ^ 233)) ^ m := by rw [mul_pow]
          _ ≤ _ := pow_le_pow_left₀ (by positivity) large_absorption m
      have hsmall : 256 * ((3 / 2 : ℝ) ^ 233) ^ m + 1 ≤
          (M : ℝ) * (1 / 3216 : ℝ) ^ m := by
        calc
          _ ≤ 257 * ((3 / 2 : ℝ) ^ 233) ^ m := by linarith only [hApow]
          _ ≤ _ := habs
          _ ≤ _ := by rw [mul_pow]; gcongr
      have hpow : (2 : ℝ) ^ (233 * m) ≤ M := by
        rw [pow_mul]
        exact hbase
      have h1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
      have htail : ((M : ℝ) + 1 + 2 ^ (233 * m)) * (1 / 3216 : ℝ) ^ m ≤
          3 * M * (1 / 3216 : ℝ) ^ m := by
        apply mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith only [hb, hsmall, htail]
  have hp := tail_envelope_to_power 20 m (by decide)
    (Nat.cast_nonneg M) (by positivity : (0 : ℝ) ≤ 2 ^ 233)
    (by norm_num : (0 : ℝ) ≤ 1 / 3216)
    (by norm_num : (0 : ℝ) ≤ 4) (by norm_num : (0 : ℝ) ≤ 16384)
    (show (M : ℝ) ≤ ((2 : ℝ) ^ 233) ^ (m + 1) by exact_mod_cast hupper.le)
    large_root (by norm_num : (4 : ℝ) ^ 20 * 2 ^ 233 ≤ 16384 ^ 20)
  exact hfinite.trans (by simpa using hp)

/-- The existing actual minimum population now has an explicit bound at
every positive cutoff, without an auxiliary block clock. -/
theorem ordinaryOrbitMinimaUpTo_card_le {M : ℕ} (hM : 0 < M) :
    ((ordinaryOrbitMinimaUpTo M).card : ℝ) ≤
      16384 * (M : ℝ) ^ (19 / 20 : ℝ) := by
  classical
  apply minimum_set_card_le_power hM
  · intro n hn
    change n ∈ (range (M + 1)).filter (fun a => ∀ t, a ≤ collatzStep^[t] a) at hn
    exact Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hn).1)
  · intro n hn
    change n ∈ (range (M + 1)).filter (fun a => ∀ t, a ≤ collatzStep^[t] a) at hn
    exact (mem_filter.mp hn).2

/-- An unconditional power bound on actual high fourfold arms which have
genuine visitors below a common cutoff. The arm injection is the accepted
ordinary-orbit theorem in FourfoldSideScarcity. -/
theorem fourfold_arms_with_low_visitors_card_le {r M : ℕ} (hM : 0 < M)
    (hescape : ∀ B, ∃ j, B < collatzStep^[j] r) (S : Finset ℕ)
    (hodd : ∀ i ∈ S, Odd (collatzStep^[i] r) ∧ Odd (collatzStep^[i+2] r))
    (hhigh : ∀ i ∈ S, ∀ t, M < collatzStep^[t] (collatzStep^[i+2] r))
    (hVisits : ∀ i ∈ S, ∃ a ≤ M, reachesTarget (4 * collatzStep^[i+2] r) a) :
    (S.card : ℝ) ≤ 16384 * (M : ℝ) ^ (19 / 20 : ℝ) := by
  have hc : (S.card : ℝ) ≤ (ordinaryOrbitMinimaUpTo M).card := by
    exact_mod_cast card_fourfold_arms_le_minima_of_low_visitors hescape S hodd hhigh hVisits
  exact hc.trans (ordinaryOrbitMinimaUpTo_card_le hM)

/-- The full-mass arm count retains one shared failed-landing fraction;
the low-minimum term is now unconditional and explicit. -/
theorem large_fourfold_arms_card_le {r M N : ℕ} (hM : 0 < M)
    (hescape : ∀ B, ∃ j, B < collatzStep^[j] r) (S : Finset ℕ)
    (hodd : ∀ i ∈ S, Odd (collatzStep^[i] r) ∧ Odd (collatzStep^[i+2] r))
    (hhigh : ∀ i ∈ S, ∀ t, M < collatzStep^[t] (collatzStep^[i+2] r))
    {ε : ℝ} (hε : 0 < ε)
    (hlarge : ∀ i ∈ S, ε ≤ predecessorFraction (4 * collatzStep^[i+2] r) N) :
    (S.card : ℝ) ≤ 16384 * (M : ℝ) ^ (19 / 20 : ℝ) +
      positiveStartsFraction (fun n => firstOddLanding M n = none) N / ε := by
  have hc := card_large_fourfold_arms_le_minima_add_failure hescape S hodd hhigh hε hlarge
  have hm := ordinaryOrbitMinimaUpTo_card_le hM
  linarith only [hc, hm]

/-- An explicit remaining incidence target sufficient for the original
NoDivergentOrbit obligation. The existence of these low visitors is still
an assumption, not a consequence of the power estimate. -/
theorem noDivergentOrbit_of_many_low_fourfold_visitors
    (hArms : ∀ r : ℕ, 0 < r → (∀ B, ∃ j, B < collatzStep^[j] r) →
      ∃ (M : ℕ) (S : Finset ℕ), 0 < M ∧
        (∀ i ∈ S, Odd (collatzStep^[i] r) ∧ Odd (collatzStep^[i+2] r)) ∧
        (∀ i ∈ S, ∀ t, M < collatzStep^[t] (collatzStep^[i+2] r)) ∧
        (16384 * (M : ℝ) ^ (19 / 20 : ℝ) < (S.card : ℝ)) ∧
        (∀ i ∈ S, ∃ a ≤ M, reachesTarget (4 * collatzStep^[i+2] r) a)) :
    NoDivergentOrbit := by
  intro r hr
  by_contra! hescape
  obtain ⟨M, S, hM, hodd, hhigh, hcard, hvisit⟩ := hArms r hr hescape
  exact (not_lt_of_ge (fourfold_arms_with_low_visitors_card_le hM hescape S hodd hhigh hvisit)) hcard

#print axioms large_oddCount_card
#print axioms low_count_minimum_bound
#print axioms minimum_set_card_le_block
#print axioms minimum_set_card_le_power
#print axioms ordinaryOrbitMinimaUpTo_card_le
#print axioms fourfold_arms_with_low_visitors_card_le
#print axioms large_fourfold_arms_card_le
#print axioms noDivergentOrbit_of_many_low_fourfold_visitors

end CollatzConjecture.OrbitMinimumPowerSparsity
