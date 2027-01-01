import Mathlib

/-!
# General fixed and variable quantiles: abstract core

Part `lean-f1777606e25a`.  Abstract quantile core: the least word
quantile at success level `p` from a monotone success fraction,
two-sided `Θ`-style bounds from explicit tail/offset hypotheses,
the high-quantile order `k²/(1-p)²` on `log(1+|c|) ≤ A·k²`, and
exact origin behaviour.

Explicit remaining, not proved here: `WalletUniversalMedian`,
`WalletUniformOffset.physical`, `WalletUniformTail.scale`
instantiation and actual all-lift word fractions, toward a
verified word horizon for the original buyer/donor pair for
`noDivergentOrbit` / `noNontrivialCycle`.  Collatz is not proved.
-/

namespace WordQuantileCore

/-- Least word quantile: least `n` whose success fraction reaches
`p`, when such an `n` exists. -/
noncomputable def quantile (frac : ℕ → ℝ) (p : ℝ)
    (h : ∃ n, p ≤ frac n) : ℕ :=
  Nat.find h

theorem quantile_spec (frac : ℕ → ℝ) (p : ℝ)
    (h : ∃ n, p ≤ frac n) : p ≤ frac (quantile frac p h) :=
  Nat.find_spec h

theorem quantile_minimal (frac : ℕ → ℝ) (p : ℝ)
    (h : ∃ n, p ≤ frac n) {m : ℕ} (hm : m < quantile frac p h) :
    ¬ p ≤ frac m :=
  Nat.find_min h hm

theorem quantile_le_of_reaches (frac : ℕ → ℝ) (p : ℝ)
    (h : ∃ n, p ≤ frac n) {n : ℕ} (hn : p ≤ frac n) :
    quantile frac p h ≤ n :=
  Nat.find_min' h hn

/-- Monotone fractions: quantile is monotone in the success level. -/
theorem quantile_mono_level (frac : ℕ → ℝ) {p q : ℝ}
    (hpq : p ≤ q) (hq : ∃ n, q ≤ frac n) :
    quantile frac p ⟨quantile frac q hq,
      le_trans hpq (quantile_spec frac q hq)⟩ ≤ quantile frac q hq :=
  quantile_le_of_reaches frac p _ (le_trans hpq (quantile_spec frac q hq))

/-- Upper bound from a tail hypothesis: if the fraction reaches
`p` by word length `C·(k² + log(1+|c|))`, the quantile is at most
that horizon.  This is the uniform-as-`p→1` side only when `C`
is supplied independent of `p` by the caller. -/
theorem quantile_upper (frac : ℕ → ℝ) {p C k c : ℝ}
    (h : ∃ n, p ≤ frac n) (hC : 0 ≤ C)
    (hreach : p ≤ frac ⌈C * (k ^ 2 + Real.log (1 + |c|))⌉₊) :
    (quantile frac p h : ℝ) ≤ C * (k ^ 2 + Real.log (1 + |c|)) + 1 := by
  have hle := quantile_le_of_reaches frac p h hreach
  calc (quantile frac p h : ℝ)
      ≤ ⌈C * (k ^ 2 + Real.log (1 + |c|))⌉₊ := by exact_mod_cast hle
    _ ≤ C * (k ^ 2 + Real.log (1 + |c|)) + 1 :=
        le_of_lt (Nat.ceil_lt_add_one (mul_nonneg hC
          (add_nonneg (sq_nonneg k)
            (Real.log_nonneg (by
              have : (0:ℝ) ≤ |c| := abs_nonneg c; linarith)))))

/-- Lower bound from an offset hypothesis: if below
`c₀·(k² + log(1+|c|))` the fraction stays below `p`, the quantile
exceeds that threshold: matching `Θ_p` order with the upper side. -/
theorem quantile_lower (frac : ℕ → ℝ) {p c₀ k c : ℝ}
    (h : ∃ n, p ≤ frac n)
    (hbelow : ∀ n : ℕ, (n : ℝ) ≤ c₀ * (k ^ 2 + Real.log (1 + |c|)) →
      frac n < p) :
    c₀ * (k ^ 2 + Real.log (1 + |c|)) < quantile frac p h := by
  by_contra hle
  push_neg at hle
  exact absurd (quantile_spec frac p h)
    (not_le_of_gt (hbelow _ hle))

/-- High-quantile order algebra: on `log(1+|c|) ≤ A·k²`, the
horizon `(k² + log(1+|c|))/(1-p)²` is at most
`(1+A)·k²/(1-p)²`, constants depending only on `A`. -/
theorem high_quantile_order {k c A p : ℝ} (hA : 0 ≤ A)
    (hk : 0 ≤ k) (hp : p < 1)
    (hlog : Real.log (1 + |c|) ≤ A * k ^ 2) :
    (k ^ 2 + Real.log (1 + |c|)) / (1 - p) ^ 2
      ≤ (1 + A) * k ^ 2 / (1 - p) ^ 2 := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  nlinarith [hlog, sq_nonneg k, hA]

/-- The `p ≥ 0.9` regime: `1/(1-p)²` is the explicit blow-up
factor, at least `100` there; no uniformity as `p → 1` is claimed
for this factor. -/
theorem blowup_at_nine_tenths {p : ℝ} (hp : 9 / 10 ≤ p) (hp1 : p < 1) :
    100 ≤ 1 / (1 - p) ^ 2 := by
  have h : (0 : ℝ) < 1 - p := by linarith
  have h2 : (1 - p) ^ 2 ≤ (1 / 10) ^ 2 := by
    apply sq_le_sq' <;> linarith
  rw [le_div_iff₀ (by positivity)]
  nlinarith [h2]

/-- Exact origin: at `c = 0` the logarithmic term vanishes, so the
horizon is purely `k²` order. -/
theorem origin_log_zero : Real.log (1 + |(0 : ℝ)|) = 0 := by simp

end WordQuantileCore
