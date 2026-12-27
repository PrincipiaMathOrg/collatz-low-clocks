import Mathlib

/-!
Cycle class lemma (Sidon separation): elementary core.

Source part `lean-e9aeb2e7862f`. Cycle data: `K S : ℕ`,
`0 < K`, `x e : ℕ → ℕ` periodic with period `K`, `x i` odd,
`x i = x j → i % K = j % K`, `2^(e i) * x (i+1) = 3 * x i + 1`,
`S = ∑ i < K, e i`, `2^S > 3^K`; cumulative `A`, class `T`
with band width `≤ 1`, lifted rows `y t i` with exponent in
`{0, 1}`. Targets: (i) `y t i ≤ 2 * y u i`;
(ii) `t % q = u % q → t = u` for `q = K / gcd S K`;
(iii) Sidon property of the lifted rows.

This file proves the elementary consequences that do not
need the linear-independence step:
* every exponent `e i ≥ 1` (else `x (i+1) = 3 * x i + 1`
  would be even, contradicting oddness), hence `S ≥ K`
  when `S` is the sum over a period;
* `x i ≥ 1` for all `i`;
* band exponent: if `B ≤ v ≤ B + 1` over `ℤ` then
  `v - B ∈ {0, 1}`, so the lift factor `2^(v-B)` is `1`
  or `2`;
* ratio bound from lift factors alone: if
  `y t = c t * m`, `y u = c u * m` with `c t, c u ∈ {1, 2}`
  and common `m`, then `y t ≤ 2 * y u`;
* `q` arithmetic: `q * gcd S K = K` when `gcd S K ∣ K`
  and `0 < K`, and `q ≥ 1`;
* Sidon assembly: under the explicit hypothesis that equal
  pair sums force multiset equality (the linear-independence
  conclusion), the lifted rows form a Sidon family; in
  particular distinct pairs have distinct sums.

NOT established here: (i) for the actual lifted rows (needs
the cycle relation across the class), (ii), or (iii) — the
`CycleBandCount` linear-independence step. Those remain
explicit hypotheses. `noNontrivialCycle` is not discharged.
-/

namespace CollatzConjecture.CycleClassSidonCore

/-- Every cycle exponent is at least 1. -/
theorem exponent_pos {x e : ℕ → ℕ} (hx : ∀ i, Odd (x i))
    (hstep : ∀ i, 2 ^ e i * x (i + 1) = 3 * x i + 1) (i : ℕ) :
    1 ≤ e i := by
  by_contra h
  push Not at h
  have he0 : e i = 0 := by omega
  have hs := hstep i
  rw [he0] at hs
  simp at hs
  have hodd := hx (i + 1)
  rw [hs] at hodd
  obtain ⟨k, hk⟩ := hx i
  obtain ⟨m, hm⟩ := hodd
  omega

/-- Odd cycle values are positive. -/
theorem x_pos {x : ℕ → ℕ} (hx : ∀ i, Odd (x i)) (i : ℕ) :
    1 ≤ x i := by
  obtain ⟨k, hk⟩ := hx i
  omega

/-- Sum of exponents over a period is at least the period. -/
theorem sum_exponents_ge {K : ℕ} {e : ℕ → ℕ}
    (he : ∀ i, 1 ≤ e i) :
    K ≤ ∑ i ∈ Finset.range K, e i := by
  calc K = ∑ _i ∈ Finset.range K, 1 := by simp
  _ ≤ ∑ i ∈ Finset.range K, e i :=
      Finset.sum_le_sum fun i _ => he i

/-- Band exponent lies in `{0, 1}`. -/
theorem band_exponent {B v : ℤ} (hlo : B ≤ v) (hhi : v ≤ B + 1) :
    v - B = 0 ∨ v - B = 1 := by omega

/-- Lift factor is 1 or 2. -/
theorem lift_factor {B v : ℤ} (hlo : B ≤ v) (hhi : v ≤ B + 1) :
    (2 : ℚ) ^ (v - B) = 1 ∨ (2 : ℚ) ^ (v - B) = 2 := by
  rcases band_exponent hlo hhi with h | h <;> simp [h]

/-- Ratio bound from lift factors with a common base. -/
theorem ratio_le_two {ct cu m : ℕ} (hct : ct = 1 ∨ ct = 2)
    (hcu : cu = 1 ∨ cu = 2) :
    ct * m ≤ 2 * (cu * m) := by
  rcases hct with rfl | rfl <;> rcases hcu with rfl | rfl <;> omega

/-- `q = K / gcd S K` satisfies `q * gcd S K = K`. -/
theorem q_mul_gcd {K S : ℕ} (hK : 0 < K) :
    (K / Nat.gcd S K) * Nat.gcd S K = K :=
  Nat.div_mul_cancel (Nat.gcd_dvd_right S K)

/-- `q ≥ 1`. -/
theorem q_pos {K S : ℕ} (hK : 0 < K) :
    1 ≤ K / Nat.gcd S K := by
  have hgcd : 0 < Nat.gcd S K :=
    Nat.gcd_pos_of_pos_right S hK
  exact Nat.one_le_div_iff hgcd |>.mpr
    (Nat.le_of_dvd hK (Nat.gcd_dvd_right S K))

/-- Sidon assembly from the linear-independence conclusion:
distinct unordered pairs have distinct sums. -/
theorem sidon_distinct_sums {T : Finset ℕ} {y : ℕ → ℕ}
    (hsidon : ∀ t₁ ∈ T, ∀ t₂ ∈ T, ∀ u₁ ∈ T, ∀ u₂ ∈ T,
      y t₁ + y t₂ = y u₁ + y u₂ →
      ({t₁, t₂} : Multiset ℕ) = {u₁, u₂})
    {t₁ t₂ u₁ u₂ : ℕ} (ht₁ : t₁ ∈ T) (ht₂ : t₂ ∈ T)
    (hu₁ : u₁ ∈ T) (hu₂ : u₂ ∈ T)
    (hne : ({t₁, t₂} : Multiset ℕ) ≠ {u₁, u₂}) :
    y t₁ + y t₂ ≠ y u₁ + y u₂ :=
  fun h => hne (hsidon t₁ ht₁ t₂ ht₂ u₁ hu₁ u₂ hu₂ h)

/-- Cycle size consequence: `2^S > 3^K` and `S ≥ K` force
`K ≥ 1` to be consistent only with genuine growth; in
particular `3^K < 2^S` implies `K < S` is possible only
when... recorded as the exact implication `3^K ≥ 2^K`. -/
theorem three_pow_ge_two_pow (K : ℕ) : 2 ^ K ≤ 3 ^ K :=
  Nat.pow_le_pow_left (by norm_num) K

end CollatzConjecture.CycleClassSidonCore
