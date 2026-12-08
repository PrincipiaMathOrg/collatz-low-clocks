import Mathlib
import Collatz.Community.Ledger.CycleMinimumSite
import Collatz.Community.Ledger.PeriodicRankExclusion

/-!
# The repeated-stretch cycle exclusion under the ledger's named Rhin hypothesis

Opus 5.5 via Claude Code, for the Cycle arithmetic route.

`twoLog_of_rhin`: `PeriodicRank.RhinTwoLogBound` (Rhin's lower bound for `|s log 2 − n log 3|`,
the ledger's named outside hypothesis, also used by `eventually_no_periodic_cycle_of_rhin` and
`actual_phaseMaximum_bound`) implies the hypothesis of `cycle_min_site_bound`:
`3^k < 2^A`, `1 ≤ k ≤ A` ⇒ `2^A < 485·A^14·(2^A − 3^k)`.
Proof: `Λ = A log 2 − k log 3 > 1/(484 k^14)`; `e^Λ ≥ 1 + Λ` gives `(1+Λ) 3^k ≤ 2^A`, hence
`Λ 2^A ≤ (1+Λ) D` and `2^A ≤ (1 + 484 k^14) D < 485 A^14 D`.

`no_cycle_of_strong_cover_rhin`: under `RhinTwoLogBound`, no positive shortcut cycle with
`3^k < 2^A` is covered by strong repeated stretches (any number of them), the threshold being
`StrongStretch … (162 A^15) G`. Its only non-Lean input is the same named hypothesis the
ledger's other cycle-family exclusions use.
-/

namespace CollatzConjecture.RepeatedStretchSites

open Function CollatzConjecture.SignedPrefixGate

theorem twoLog_of_rhin (hrhin : PeriodicRank.RhinTwoLogBound) (A k : ℕ) (hk1 : 1 ≤ k)
    (hkA : k ≤ A) (hk : 3 ^ k < 2 ^ A) :
    2 ^ A < 485 * A ^ 14 * (2 ^ A - 3 ^ k) := by
  have hA2 : 2 ≤ A := by
    by_contra h
    have h1 : A ≤ 1 := by omega
    have h3 : 3 ≤ 3 ^ k := by
      calc 3 = 3 ^ 1 := by norm_num
        _ ≤ 3 ^ k := Nat.pow_le_pow_right (by norm_num) hk1
    have h2 : 2 ^ A ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) h1
    omega
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hkpos : (0 : ℝ) < k := by linarith
  have hkAR : (k : ℝ) ≤ A := by exact_mod_cast hkA
  have hAR : (2 : ℝ) ≤ A := by exact_mod_cast hA2
  -- Λ > 0
  have hkZ : (3 : ℝ) ^ k < 2 ^ A := by exact_mod_cast hk
  have hΛpos : 0 < (A : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3 := by
    have := Real.log_lt_log (by positivity) hkZ
    rw [Real.log_pow, Real.log_pow] at this
    linarith
  -- Rhin: Λ > 1/(484 k^14)
  have hrh := hrhin k (by exact_mod_cast hk1) (A : ℤ)
  simp only [Int.cast_natCast] at hrh
  rw [abs_of_pos hΛpos] at hrh
  have hp : (k : ℝ) ^ (133 / 10 : ℝ) ≤ (k : ℝ) ^ 14 := by
    rw [← Real.rpow_natCast (k : ℝ) 14]
    exact Real.rpow_le_rpow_of_exponent_le hkR (by norm_num)
  have hrpos : (0 : ℝ) < (k : ℝ) ^ (133 / 10 : ℝ) := Real.rpow_pos_of_pos hkpos _
  have hk14 : (0 : ℝ) < (k : ℝ) ^ 14 := by positivity
  have hrh' : 1 / (484 * (k : ℝ) ^ 14) < (A : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3 := by
    refine lt_of_le_of_lt ?_ hrh
    apply one_div_le_one_div_of_le (mul_pos (by norm_num) hrpos)
    linarith
  generalize hL : (A : ℝ) * Real.log 2 - (k : ℝ) * Real.log 3 = Λ at hΛpos hrh'
  have hc : 1 ≤ 484 * (k : ℝ) ^ 14 * Λ := by
    rw [div_lt_iff₀ (by positivity)] at hrh'
    linarith
  -- e^Λ = 2^A / 3^k ≥ 1 + Λ
  have hexpΛ : Real.exp Λ = (2 : ℝ) ^ A / 3 ^ k := by
    rw [← hL, Real.exp_sub, Real.exp_nat_mul, Real.exp_nat_mul,
      Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.exp_log (by norm_num : (0 : ℝ) < 3)]
  have h3pos : (0 : ℝ) < 3 ^ k := by positivity
  have hexp : (1 + Λ) * (3 : ℝ) ^ k ≤ 2 ^ A := by
    have := Real.add_one_le_exp Λ
    rw [hexpΛ, le_div_iff₀ h3pos] at this
    linarith
  set D : ℝ := (2 : ℝ) ^ A - 3 ^ k with hD
  have hDpos : 0 < D := by rw [hD]; linarith
  have h1 : Λ * (2 : ℝ) ^ A ≤ (1 + Λ) * D := by rw [hD]; nlinarith
  have hcD : 1 * D ≤ 484 * (k : ℝ) ^ 14 * Λ * D := mul_le_mul_of_nonneg_right hc hDpos.le
  have h2 : Λ * (2 : ℝ) ^ A ≤ Λ * ((1 + 484 * (k : ℝ) ^ 14) * D) := by nlinarith
  have h3 : (2 : ℝ) ^ A ≤ (1 + 484 * (k : ℝ) ^ 14) * D := le_of_mul_le_mul_left h2 hΛpos
  have hkk : (k : ℝ) ^ 14 ≤ (A : ℝ) ^ 14 := pow_le_pow_left₀ hkpos.le hkAR 14
  have hA1 : (1 : ℝ) < (A : ℝ) ^ 14 := one_lt_pow₀ (by linarith) (by norm_num)
  have h4 : (1 + 484 * (k : ℝ) ^ 14) < 485 * (A : ℝ) ^ 14 := by linarith
  have h5 : (2 : ℝ) ^ A < 485 * (A : ℝ) ^ 14 * D :=
    lt_of_le_of_lt h3 (mul_lt_mul_of_pos_right h4 hDpos)
  have : ((2 ^ A : ℕ) : ℝ) < ((485 * A ^ 14 * (2 ^ A - 3 ^ k) : ℕ) : ℝ) := by
    push_cast [Nat.cast_sub hk.le]
    rw [hD] at h5
    linarith
  exact_mod_cast this

/-- The any-number repeated-stretch cycle exclusion under the ledger's named Rhin bound. -/
theorem no_cycle_of_strong_cover_rhin (hrhin : PeriodicRank.RhinTwoLogBound)
    (a A G : ℕ) (hA : 1 ≤ A) (ha : 0 < a) (hcyc : shortcutStep^[A] a = a)
    (hk : 3 ^ oddCount A a < 2 ^ A)
    (hcover : ∀ n < A, ∃ p B r m C, Stretch (shortcutStep^[p] a) B r m C ∧ 1 ≤ m ∧
      ((2 : ℤ) ^ B - 3 ^ r) * ((shortcutStep^[p] a : ℕ) : ℤ) - C ≠ 0 ∧
      StrongStretch B r m (162 * A ^ 15) G ∧ p ≤ n ∧ n ≤ p + m * B + G) : False := by
  have hk1 : 1 ≤ oddCount A a := by
    by_contra h0
    have h0' : oddCount A a = 0 := by omega
    have hz := cycle_min_ineq a A 0 ha hcyc (fun n _ => Nat.zero_le _)
    simp only [h0', pow_zero, mul_one] at hz
    have h2 : 2 ≤ 2 ^ A := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ A := Nat.pow_le_pow_right (by norm_num) hA
    omega
  exact no_cycle_of_strong_cover_twoLog a A G hA ha hcyc hk
    (twoLog_of_rhin hrhin A _ hk1 (oddCount_le A a) hk) hcover

#print axioms twoLog_of_rhin
#print axioms no_cycle_of_strong_cover_rhin

end CollatzConjecture.RepeatedStretchSites
