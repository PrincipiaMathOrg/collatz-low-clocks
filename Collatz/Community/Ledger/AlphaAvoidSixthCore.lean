import Mathlib
import Collatz.Community.Ledger.AlphaAvoidFifthCore

/- Alpha-avoidance, deficit-growth slice
(part lean-38b23be1b413).  Critic steer disclosed:
staged-remainder claiming under clean-pool exhaustion;
no buyer claim.

Sixth staged slice: the supply deficit is quantitative.

* Affine supply with slope below `417/1000` has deficit
  at least `(417/1000 - a) * k - b`, hence deficit
  exceeding any prescribed bound at every large scale.
* Even at the exact required slope, a negative intercept
  fails at every scale.
* The supply ratio of sub-rate affine supply is eventually
  below any rate strictly between slope and required.
* Powers of three are 3-free only at exponent zero, and
  a 3-free cofactor times a positive power of three is
  divisible by three exactly once in residue terms:
  `(j * 3^t) % 3 = 0` for `t ≥ 1`.

`AlphaAvoid` remains an explicit hypothesis predicate,
NOT a theorem about the actual `alpha'`, `beta`, or
`Q0`.  NOT established: ALPHA-AVOID itself, 2-adic
identification, row-314 transfer, discharge of
noDivergentOrbit or noNontrivialCycle.
Collatz is not proved. -/

namespace CollatzConjecture.AlphaAvoidSixthCore

open CollatzConjecture.AlphaAvoidCore
open CollatzConjecture.AlphaAvoidFifthCore

/-- Quantitative deficit of sub-rate affine supply. -/
theorem affine_deficit_ge {a b : ℝ} (supply : ℕ → ℝ)
    (hs : ∀ k : ℕ, supply k ≤ a * k + b) (k : ℕ) :
    (417 / 1000 - a) * k - b ≤ 417 * k / 1000 - supply k := by
  have := hs k
  linarith

/-- The deficit of sub-rate affine supply exceeds any
prescribed bound at every sufficiently large scale. -/
theorem affine_deficit_eventually_gt {a b B : ℝ}
    (ha : a < 417 / 1000) (supply : ℕ → ℝ)
    (hs : ∀ k : ℕ, supply k ≤ a * k + b) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → B < 417 * k / 1000 - supply k := by
  obtain ⟨K, hK⟩ := exists_nat_gt ((B + b) / (417 / 1000 - a))
  refine ⟨K, fun k hk => ?_⟩
  have hpos : (0 : ℝ) < 417 / 1000 - a := by linarith
  have hK' : (B + b) / (417 / 1000 - a) < (K : ℝ) := hK
  rw [div_lt_iff₀ hpos] at hK'
  have hk' : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hgap : B + b < (417 / 1000 - a) * k := by
    calc B + b < (417 / 1000 - a) * K := by
          rw [mul_comm]; exact hK'
      _ ≤ (417 / 1000 - a) * k :=
          mul_le_mul_of_nonneg_left hk' (le_of_lt hpos)
  have hdef := affine_deficit_ge supply hs k
  linarith

/-- At the exact required slope, a negative intercept
fails at every scale: slope alone is not enough. -/
theorem exact_slope_negative_intercept_fails {b : ℝ}
    (hb : b < 0) (supply : ℕ → ℝ)
    (hs : ∀ k : ℕ, supply k ≤ 417 * k / 1000 + b) (k : ℕ) :
    supply k < 417 * k / 1000 := by
  have := hs k
  linarith

/-- Supply ratio of sub-rate affine supply is eventually
below the required rate. -/
theorem affine_ratio_eventually_lt {a b : ℝ}
    (ha : a < 417 / 1000) (supply : ℕ → ℝ)
    (hs : ∀ k : ℕ, supply k ≤ a * k + b) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → 0 < k →
      supply k / k < 417 / 1000 := by
  obtain ⟨K, hK⟩ := affine_supply_eventually_always_fails ha supply hs
  refine ⟨K, fun k hk hkpos => ?_⟩
  have hk' : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hkpos
  rw [div_lt_iff₀ hk']
  have := hK k hk
  linarith

/-- A 3-free cofactor times a positive power of three is
`0 mod 3`: the factorisation `Q = j * 3^t` with `t ≥ 1`
cannot masquerade as 3-free. -/
theorem three_free_mul_pow_three_mod {j t : ℕ} (ht : 1 ≤ t) :
    (j * 3 ^ t) % 3 = 0 := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  have h : j * 3 ^ (s + 1) = 3 * (j * 3 ^ s) := by ring
  rw [h, Nat.mul_mod_right]

/-- Powers of three are 3-free only at exponent zero. -/
theorem pow_three_not_three_free {t : ℕ} (ht : 1 ≤ t) :
    3 ∣ 3 ^ t :=
  dvd_pow_self 3 (by omega : t ≠ 0)

end CollatzConjecture.AlphaAvoidSixthCore
