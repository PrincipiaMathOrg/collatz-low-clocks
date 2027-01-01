import Mathlib

/-!
# Exact synchronous-return Kraft cap `2^-33` (abstract core)

Part `lean-adbcc2de24d8`. Exact stratum arithmetic at cap `2^-33`:

* a stratum with `count * 2^33 = total` has exact fraction `2^-33`;
* if this exact scaling holds at every depth, the fraction is `2^-33`
  at all depths;
* disjoint strata each of measure exactly `2^-33` with total measure
  at most `1` number at most `2^33` (the Kraft cap);
* Kraft weights `(1/2)^len` with `len ≥ 33` are each at most `2^-33`,
  so their sum is at most `card / 2^33`;
* the odd-step exponent `O + 61/70` is recorded exactly through
  seventieth powers: `3^(70*O + 61) = 3^61 * (3^70)^O`.

No first-return word construction, OnePerPair statement, or Collatz
instantiation is claimed; OnePerPair remains explicitly unproved.
-/

namespace SynchronousReturnKraftCap

open Finset

/-- The exact cap denominator. -/
theorem cap_denominator : 2 ^ 33 = 8589934592 := by norm_num

/-- Exact stratum fraction: `count * 2^33 = total` gives fraction
exactly `2^-33`. -/
theorem stratum_fraction {count total : ℕ}
    (htotal : 0 < total) (h : count * 2 ^ 33 = total) :
    (count : ℚ) / total = 1 / 2 ^ 33 := by
  have htotal' : (total : ℚ) ≠ 0 := by exact_mod_cast htotal.ne'
  have h' : (count : ℚ) * 2 ^ 33 = total := by exact_mod_cast h
  field_simp
  linarith

/-- All-depths exactness: exact scaling at every depth gives the same
fraction `2^-33` at every depth. -/
theorem stratum_fraction_all_depths {count total : ℕ → ℕ}
    (htotal : ∀ d, 0 < total d)
    (h : ∀ d, count d * 2 ^ 33 = total d) :
    ∀ d, (count d : ℚ) / total d = 1 / 2 ^ 33 :=
  fun d => stratum_fraction (htotal d) (h d)

/-- Kraft cap: strata of exact measure `2^-33` with total measure at
most `1` number at most `2^33`. -/
theorem card_le_cap {ι : Type*} {s : Finset ι} {μ : ι → ℚ}
    (hμ : ∀ i ∈ s, μ i = 1 / 2 ^ 33)
    (htotal : ∑ i ∈ s, μ i ≤ 1) :
    s.card ≤ 2 ^ 33 := by
  have hsum : ∑ i ∈ s, μ i = s.card / 2 ^ 33 := by
    rw [Finset.sum_congr rfl hμ]
    simp [Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hsum] at htotal
  have hpos : (0 : ℚ) < 2 ^ 33 := by positivity
  have hcard : (s.card : ℚ) ≤ 2 ^ 33 := by
    have := (div_le_one hpos).mp htotal
    exact this
  exact_mod_cast hcard

/-- Each Kraft weight with length at least `33` is at most `2^-33`. -/
theorem kraft_weight_le_cap {len : ℕ} (hlen : 33 ≤ len) :
    (1 / 2 : ℚ) ^ len ≤ 1 / 2 ^ 33 := by
  have h : (1 / 2 : ℚ) ^ len ≤ (1 / 2) ^ 33 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hlen
  calc (1 / 2 : ℚ) ^ len ≤ (1 / 2) ^ 33 := h
    _ = 1 / 2 ^ 33 := by rw [div_pow]; norm_num

/-- Sum form: Kraft weights of length at least `33` sum to at most
`card / 2^33`; in particular a Kraft sum at most `1` is compatible
with at most `2^33` such words at exact cap weight. -/
theorem kraft_sum_le {ι : Type*} {s : Finset ι} {len : ι → ℕ}
    (hlen : ∀ i ∈ s, 33 ≤ len i) :
    ∑ i ∈ s, (1 / 2 : ℚ) ^ len i ≤ s.card / 2 ^ 33 := by
  calc ∑ i ∈ s, (1 / 2 : ℚ) ^ len i
      ≤ ∑ _i ∈ s, 1 / 2 ^ 33 :=
        Finset.sum_le_sum fun i hi => kraft_weight_le_cap (hlen i hi)
    _ = s.card / 2 ^ 33 := by
        simp [Finset.sum_const, nsmul_eq_mul]
        ring

/-- Odd-step exponent recorded through seventieth powers:
`3^(70*O + 61) = 3^61 * (3^70)^O`, the exact integer form of the
`3^(O + 61/70)` synchronous step factor. -/
theorem odd_step_exponent (O : ℕ) :
    (3 : ℚ) ^ (70 * O + 61) = 3 ^ 61 * (3 ^ 70) ^ O := by
  rw [pow_add, pow_mul]
  ring

/-- Synchronous return summary: exact fraction at all depths plus the
Kraft cap on the number of exact-cap strata. -/
theorem synchronous_return_cap {count total : ℕ → ℕ}
    {ι : Type*} {s : Finset ι} {μ : ι → ℚ}
    (htotal : ∀ d, 0 < total d)
    (hscale : ∀ d, count d * 2 ^ 33 = total d)
    (hμ : ∀ i ∈ s, μ i = 1 / 2 ^ 33)
    (hsum : ∑ i ∈ s, μ i ≤ 1) :
    (∀ d, (count d : ℚ) / total d = 1 / 2 ^ 33) ∧ s.card ≤ 2 ^ 33 :=
  ⟨stratum_fraction_all_depths htotal hscale, card_le_cap hμ hsum⟩

end SynchronousReturnKraftCap
