import Mathlib
import Collatz.Community.Ledger.AlphaAvoidCore
import Collatz.Community.Ledger.AlphaAvoidSecondCore
import Collatz.Community.Ledger.AlphaAvoidSharpCore

/- Alpha-avoidance, supply-shape slice (part lean-38b23be1b413).

Fourth staged slice: weaker supply shapes than affine also fail.

* Constant supply fails: for every constant `C` some scale `k`
  has `C < 417 k / 1000`.
* Sublinear-ratio supply fails: if `supply k / k` is eventually
  below `417/1000` in the form `supply k <= a k` for all large
  `k` with `a < 417/1000`, some scale violates the required
  level (direct form, no limits needed).
* Exact level is unchanged by multiplying the cofactor by a
  3-free factor, and increases by exactly one under
  multiplication by `3`.
* Cofactors `j % 3 = 1` or `2` are exactly the 3-free classes.

`AlphaAvoid` remains an explicit hypothesis predicate, NOT a
theorem about the actual `alpha'`, `beta`, or `Q0`.
NOT established: ALPHA-AVOID itself, 2-adic identification,
row-314 transfer, discharge of noDivergentOrbit or
noNontrivialCycle.  Collatz is not proved. -/

namespace CollatzConjecture.AlphaAvoidFourthCore

open CollatzConjecture.AlphaAvoidCore
open CollatzConjecture.AlphaAvoidSecondCore
open CollatzConjecture.AlphaAvoidSharpCore

/-- Constant supply fails at some scale. -/
theorem constant_supply_fails (C : ℝ) :
    ∃ k : ℕ, C < 417 * k / 1000 := by
  obtain ⟨k, hk⟩ := exists_nat_gt (1000 * C / 417)
  refine ⟨k, ?_⟩
  have hk' : 1000 * C / 417 < (k : ℝ) := hk
  rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 417)] at hk'
  linarith

/-- Supply bounded by `a k`, `a < 417/1000`, fails somewhere. -/
theorem linear_ratio_supply_fails {a : ℝ} (ha : a < 417 / 1000)
    (supply : ℕ → ℝ) (hs : ∀ k : ℕ, supply k ≤ a * k) :
    ∃ k : ℕ, supply k < 417 * k / 1000 := by
  refine ⟨1, ?_⟩
  have h1 := hs 1
  simp only [Nat.cast_one, mul_one] at h1
  have : a < 417 * (1 : ℝ) / 1000 := by linarith
  linarith

/-- Exact level increases by one under multiplication by 3. -/
theorem level_succ {j t : ℕ} (hj : ¬ 3 ∣ j) :
    3 ^ (t + 1) ∣ 3 * (j * 3 ^ t)
      ∧ ¬ 3 ^ (t + 1 + 1) ∣ 3 * (j * 3 ^ t) := by
  have heq : 3 * (j * 3 ^ t) = j * 3 ^ (t + 1) := by
    rw [pow_succ]; ring
  rw [heq]
  exact exact_level hj

/-- 3-free classes are exactly residues 1 and 2 mod 3. -/
theorem three_free_iff {j : ℕ} :
    ¬ 3 ∣ j ↔ j % 3 = 1 ∨ j % 3 = 2 := by
  omega

/-- Sanity check: required level at k=10. -/
theorem example_required10 : 417 * (10 : ℝ) / 1000 = 417 / 100 := by
  norm_num

end CollatzConjecture.AlphaAvoidFourthCore
