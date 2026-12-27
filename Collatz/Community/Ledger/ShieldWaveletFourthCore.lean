import Mathlib
import Collatz.Community.Ledger.ShieldWaveletSharpCore

/- Shield wavelet obstruction, fourth staged slice
(part lean-c89d22e225c7).

Mixing the two phase constants cannot manufacture a contraction:

* any mixed product `(492/481)^a * (17125245/16777216)^b` with
  `(a, b) != (0, 0)` exceeds `1`, and mixed iterates with both
  exponents growing are unbounded;
* any convex combination of the two phase constants exceeds
  `1`, so averaging phases cannot certify contraction either;
* rescaling both constants by a common factor `c > 0` to bring
  them to at most `1` forces `c <= 481/492`, a quantitative
  normalisation cost;
* the envelope reciprocal `(4/3)^d` is unbounded, so envelope
  weights cannot uniformly absorb a fixed excess at large
  depth.

NOT established here: operator `T`, spaces `X_k`, norm-one `F`
in every `X_k`, restricted sup-norm limit, `P2 T^r E` identity,
or any transfer to noDivergentOrbit or noNontrivialCycle.
Collatz is not proved. -/

namespace CollatzConjecture.ShieldWaveletFourthCore

open CollatzConjecture.ShieldWaveletCore
open CollatzConjecture.ShieldWaveletSharpCore

/-- Mixed phase products exceed `1` unless both exponents
vanish. -/
theorem mixed_product_gt_one {a b : ℕ} (h : a + b ≠ 0) :
    (1 : ℝ) < (492 / 481) ^ a * (17125245 / 16777216) ^ b := by
  have h5 : (1 : ℝ) ≤ (492 / 481) ^ a :=
    one_le_pow₀ (le_of_lt phase5_gt_one)
  have h11 : (1 : ℝ) ≤ (17125245 / 16777216) ^ b :=
    one_le_pow₀ (le_of_lt phase11_gt_one)
  rcases Nat.eq_zero_or_pos a with ha | ha
  · have hb : 0 < b := by omega
    subst ha
    simp only [pow_zero, one_mul]
    exact one_lt_pow₀ phase11_gt_one (Nat.pos_iff_ne_zero.mp hb)
  · have h5' : (1 : ℝ) < (492 / 481) ^ a :=
      one_lt_pow₀ phase5_gt_one (Nat.pos_iff_ne_zero.mp ha)
    have hpos : (0 : ℝ) < (17125245 / 16777216) ^ b := by positivity
    nlinarith [mul_pos (sub_pos.mpr h5') hpos, h11]

/-- Mixed iterates along the diagonal are unbounded. -/
theorem mixed_iterates_unbounded (A : ℝ) :
    ∃ n : ℕ, A < (492 / 481 : ℝ) ^ n
      * (17125245 / 16777216) ^ n := by
  obtain ⟨n, hn⟩ := phase5_iterates_unbounded A
  refine ⟨n, lt_of_lt_of_le hn ?_⟩
  have h11 : (1 : ℝ) ≤ (17125245 / 16777216) ^ n :=
    one_le_pow₀ (le_of_lt phase11_gt_one)
  have h5 : (0 : ℝ) ≤ (492 / 481) ^ n := by positivity
  calc (492 / 481 : ℝ) ^ n = (492 / 481) ^ n * 1 := by ring
    _ ≤ (492 / 481) ^ n * (17125245 / 16777216) ^ n :=
        mul_le_mul_of_nonneg_left h11 h5

/-- Convex combinations of the phase constants exceed `1`:
averaging phases cannot certify contraction. -/
theorem convex_combo_gt_one {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 : ℝ) < t * (492 / 481) + (1 - t) * (17125245 / 16777216) := by
  have h5 := phase5_gt_one
  have h11 := phase11_gt_one
  have e1 : t * (1 : ℝ) ≤ t * (492 / 481) :=
    mul_le_mul_of_nonneg_left (le_of_lt h5) ht0
  have e2 : (1 - t) * (1 : ℝ) ≤ (1 - t) * (17125245 / 16777216) :=
    mul_le_mul_of_nonneg_left (le_of_lt h11) (by linarith)
  rcases eq_or_lt_of_le ht0 with ht | ht
  · subst ht
    simp only [zero_mul, sub_zero, one_mul, zero_add]
    exact h11
  · have e1' : t * (1 : ℝ) < t * (492 / 481) :=
      mul_lt_mul_of_pos_left h5 ht
    linarith

/-- Common rescaling of both phase constants to at most `1`
forces the factor down to at most `481/492`. -/
theorem rescale_forces_small {c : ℝ} (hc : 0 < c)
    (h5 : c * (492 / 481) ≤ 1)
    (h11 : c * (17125245 / 16777216) ≤ 1) :
    c ≤ 481 / 492 := by
  have : c * (492 / 481 : ℝ) ≤ 481 / 492 * (492 / 481) := by
    rw [show (481 / 492 : ℝ) * (492 / 481) = 1 by norm_num]
    exact h5
  exact le_of_mul_le_mul_right this (by norm_num)

/-- The envelope reciprocal is unbounded: envelope weights
cannot uniformly absorb a fixed excess at large depth. -/
theorem envelope_reciprocal_unbounded (A : ℝ) :
    ∃ d : ℕ, A < (4 / 3 : ℝ) ^ d := by
  obtain ⟨d, hd⟩ := pow_unbounded_of_one_lt A (by norm_num : (1:ℝ) < 4 / 3)
  exact ⟨d, hd⟩

/-- Exact ratio of the two phase constants exceeds `1`. -/
theorem phase_ratio_gt_one :
    (1 : ℝ) < (492 / 481) / (17125245 / 16777216) := by
  rw [one_lt_div (by norm_num)]
  exact phase5_gt_phase11

end CollatzConjecture.ShieldWaveletFourthCore
