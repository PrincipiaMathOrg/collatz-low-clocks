import Mathlib
import Collatz.Community.Ledger.AlphaAvoidCore
import Collatz.Community.Ledger.AlphaAvoidSecondCore

/- Alpha-avoidance, sharpness slice (part lean-38b23be1b413).

Third staged slice: the height-only obstruction thresholds are
exact, and weaker supply shapes still cannot work.

* threshold sharpness: required level `417k/1000` is `<= 2` at
  `k = 4` and `> 2` at `k = 5`, so `k >= 5` is the exact first
  scale where height-only `v3 <= 2` data fails;
* no affine supply with slope below `417/1000` works for all `k`:
  for `a < 417/1000` and any `b`, some `k` has
  `a * k + b < 417 * k / 1000`;
* exact 3-adic level is additive over products of 3-free
  cofactors: `(j * 3^t) * (j' * 3^t')` has exact level `t + t'`
  when `3 ∤ j` and `3 ∤ j'`;
* avoidance countermodels: constant landing `0` avoids no window,
  and `AlphaAvoid` for constant-zero landing is false at every
  `J`, so avoidance is a genuine hypothesis, not automatic.

`AlphaAvoid` remains an explicit hypothesis predicate, NOT a
theorem about the actual `alpha'`, `beta`, or `Q0`.

NOT established here: ALPHA-AVOID itself, 2-adic identification,
`v3 (Q0) <= 2` for the actual `Q0`, row-314 transfer, and any
discharge of noDivergentOrbit or noNontrivialCycle.
Collatz is not proved. -/

namespace CollatzConjecture.AlphaAvoidSharpCore

open CollatzConjecture.AlphaAvoidCore
open CollatzConjecture.AlphaAvoidSecondCore

/-- Threshold sharpness at `k = 4` versus `k = 5`. -/
theorem threshold_sharp :
    417 * (4 : ℝ) / 1000 ≤ 2 ∧ 2 < 417 * (5 : ℝ) / 1000 := by
  constructor <;> norm_num

/-- Integer threshold: `417 * k <= 2000` exactly for `k <= 4`. -/
theorem integer_threshold {k : ℕ} :
    417 * k ≤ 2000 ↔ k ≤ 4 := by omega

/-- No affine supply with slope below `417/1000` meets the required
level at every scale. -/
theorem no_affine_supply {a b : ℝ} (ha : a < 417 / 1000) :
    ∃ k : ℕ, a * k + b < 417 * k / 1000 := by
  have hgap : (0 : ℝ) < 417 / 1000 - a := by linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (b / (417 / 1000 - a))
  refine ⟨k, ?_⟩
  have hk' : b / (417 / 1000 - a) < (k : ℝ) := hk
  rw [div_lt_iff₀ hgap] at hk'
  nlinarith [hk']

/-- Exact level additivity over products of 3-free cofactors. -/
theorem level_add {j j' t t' : ℕ} (hj : ¬ 3 ∣ j) (hj' : ¬ 3 ∣ j') :
    3 ^ (t + t') ∣ (j * 3 ^ t) * (j' * 3 ^ t')
      ∧ ¬ 3 ^ (t + t' + 1) ∣ (j * 3 ^ t) * (j' * 3 ^ t') := by
  have hprod : ¬ 3 ∣ j * j' := by
    intro h
    rcases (Nat.Prime.dvd_mul Nat.prime_three).mp h with h1 | h1
    · exact hj h1
    · exact hj' h1
  have heq : (j * 3 ^ t) * (j' * 3 ^ t') = (j * j') * 3 ^ (t + t') := by
    rw [pow_add]; ring
  rw [heq]
  exact exact_level hprod

/-- Constant-zero landing avoids no window. -/
theorem constant_zero_avoids_none (J : ℕ) :
    ¬ Avoids (fun _ => 0) J := by
  intro h
  have h0 := h 0
  simp only [] at h0
  omega

/-- `AlphaAvoid` is not automatic: it fails for constant-zero
landing at every window `J`. -/
theorem alpha_avoid_not_automatic (J : ℕ) :
    ¬ AlphaAvoid (fun _ _ => 0) J := by
  intro h
  obtain ⟨_j, _t, _hj, _ht, hav⟩ := h 0
  exact constant_zero_avoids_none J hav

/-- Sanity check: required level at `k = 5` is `417/200`. -/
theorem example_required : 417 * (5 : ℝ) / 1000 = 417 / 200 := by
  norm_num

end CollatzConjecture.AlphaAvoidSharpCore
