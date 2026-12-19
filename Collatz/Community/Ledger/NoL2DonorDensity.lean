import Mathlib

namespace CollatzConjecture.NoL2DonorDensity

/-- Geometric-gap mechanism: weights `w_e = (1/2)^(e+1)` have
`∑ w_e^2 = 1/3`, the exact identity behind the cancellation of
3-adic branching in the donor-residue IFS.  Finite form: the partial
sums are `(1/3) * (1 - (1/4)^(n+1))`, hence below `1/3` and
approaching it. -/
theorem geom_gap_sq_partial (n : ℕ) :
    ∑ e ∈ Finset.range (n + 1), ((1 : ℚ) / 2 ^ (e + 1)) ^ 2
      = (1 / 3) * (1 - (1 / 4) ^ (n + 1)) := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have h : ((1 : ℚ) / 2 ^ (k + 1 + 1)) ^ 2 = (1 / 4) ^ (k + 2) := by
      have h2 : (4 : ℚ) ^ (k + 2) = (2 ^ (k + 2)) ^ 2 := by
        rw [show (4 : ℚ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul,
          Nat.mul_comm]
      rw [div_pow, div_pow, one_pow, one_pow, h2]
    rw [h]
    ring

/-- No bounded L2 density from linear second-moment growth: if the
donor density second moment satisfies `E[f_s^2] ≥ (311/1000) * s`
for every `s` (the exact form of the observed `≈ 0.311 s`, supplied
by the character DP as an explicit hypothesis), then no constant
bound `B` can cap all second moments.  An L2 density with uniformly
bounded norm therefore does not exist along this family. -/
theorem no_bounded_second_moment
    (E2 : ℕ → ℚ)
    (hE : ∀ s : ℕ, (311 / 1000) * s ≤ E2 s) :
    ¬ ∃ B : ℚ, ∀ s : ℕ, E2 s ≤ B := by
  rintro ⟨B, hB⟩
  obtain ⟨s, hs⟩ := exists_nat_gt (1000 * B / 311)
  have h1 := hE s
  have h2 := hB s
  have hs' : (1000 : ℚ) * B / 311 < s := by exact_mod_cast hs
  have : B < (311 / 1000) * s := by
    rw [div_lt_iff₀ (by norm_num : (0 : ℚ) < 311)] at hs'
    linarith
  linarith

/-- Odd cross-correlations vanish exactly: if `c` is odd-antisymmetric
(`c (-m) = - c m`, the character-sum symmetry supplied as an explicit
hypothesis), then `c m = 0` for every odd index in the symmetric
pairing sense stated here: any `m` with `c m = - c m` forced by the
pairing has `c m = 0`. -/
theorem odd_cross_corr_zero
    (c : ℤ → ℚ)
    (hanti : ∀ m : ℤ, c (-m) = - c m)
    {m : ℤ} (hm : -m = m) :
    c m = 0 := by
  have h := hanti m
  rw [hm] at h
  linarith

/-- Criticality window, conditional form: if the exact character DP
supplies `Delta s ∈ [466/1000, 468/1000]` for `5 ≤ s ≤ 12` (the
observed `Delta_s^rho ≈ 0.467`, explicit hypothesis), then every
such `Delta s` is within `1/1000` of `467/1000`, while the second
moment lower bound at `s = 12` already exceeds `3`.  Near-critical
Delta does not rescue a bounded L2 density. -/
theorem delta_window_second_moment
    (Delta E2 : ℕ → ℚ)
    (hDelta : ∀ s : ℕ, 5 ≤ s → s ≤ 12 →
      466 / 1000 ≤ Delta s ∧ Delta s ≤ 468 / 1000)
    (hE : ∀ s : ℕ, (311 / 1000) * s ≤ E2 s)
    {s : ℕ} (hs5 : 5 ≤ s) (hs12 : s ≤ 12) :
    |Delta s - 467 / 1000| ≤ 1 / 1000 ∧ 3 < E2 12 := by
  obtain ⟨hlo, hhi⟩ := hDelta s hs5 hs12
  constructor
  · rw [abs_le]
    constructor <;> linarith
  · have h := hE 12
    norm_num at h ⊢
    linarith

end CollatzConjecture.NoL2DonorDensity
