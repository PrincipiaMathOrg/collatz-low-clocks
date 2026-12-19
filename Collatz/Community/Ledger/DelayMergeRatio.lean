import Mathlib.Tactic

/-
W_{t,t-1}=t-2 delay-merge refutation core.
One zero at position j; survival after j iff 3^(k-1)>2^k for
k≥j, i.e. k≥3.  Hence j=3..t survive: t-2 words.
-/

namespace DelayMergeRatio

/-- Survival inequality fails at k=1,2 and holds k≥3 (base cases). -/
theorem survival_base :
    ¬ (3 ^ 0 > 2 ^ 1) ∧ ¬ (3 ^ 1 > 2 ^ 2) ∧ 3 ^ 2 > 2 ^ 3 := by
  norm_num

/-- Induction: 3^(k-1) > 2^k for all k ≥ 3. -/
theorem survival_of_ge_three : ∀ k : ℕ, 3 ≤ k → 2 ^ k < 3 ^ (k - 1) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h1 : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
    have h2 : 3 ^ (n + 1 - 1) = 3 * 3 ^ (n - 1) := by
      rw [show n + 1 - 1 = (n - 1) + 1 by omega, pow_succ]
      ring
    rw [h1, h2]
    omega

/-- Count of zero positions j=3..t is t-2 for t≥3. -/
theorem count_positions {t : ℕ} (ht : 3 ≤ t) :
    (Finset.Icc 3 t).card = t - 2 := by
  rw [Nat.card_Icc]
  omega

/-- Ratio refutation arithmetic: 1/(t-2) > t^(-3+eps) form
cleared for eps=0: t^3 > t-2. -/
theorem ratio_grows {t : ℕ} (ht : 5 ≤ t) : t - 2 < t ^ 3 := by
  have h : t ≤ t ^ 3 := Nat.le_self_pow (by norm_num) t
  omega

end DelayMergeRatio
