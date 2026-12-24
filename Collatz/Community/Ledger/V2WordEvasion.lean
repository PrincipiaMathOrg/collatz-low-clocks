import Mathlib

/-!
v2 word condition + bounded-height evasion conditional
(part lean-c242b672a7ca).

Exact conditional interface: the word condition `x ≡ a_w [MOD 2^(τ+1)]`
is equivalent to equality of residues mod `2^(τ+1)` and implies the
congruence at every smaller modulus; the beta residue mod 8 is computed
exactly for `beta = 5 * 3^d - 1`; the bounded-height evasion exclusion
is derived from an explicit Yu-type hypothesis (hypothesis only, no
axioms); peak multiplicity follows from no-evasive plus a total cap.
Identification of words/evasive crossings with Collatz data and Yu's
bound itself are explicit unproved inputs. Conditional interface only.
-/

namespace CollatzConjecture.V2WordEvasion

open Finset

/-- Word condition iff: `x ≡ a [MOD 2^(τ+1)]` iff residues agree. -/
theorem word_iff_residue_eq (x a τ : ℕ) :
    x ≡ a [MOD 2 ^ (τ + 1)] ↔ x % 2 ^ (τ + 1) = a % 2 ^ (τ + 1) :=
  Iff.rfl

/-- Word condition descends: congruence mod `2^(τ+1)` implies
congruence mod `2^σ` for `σ ≤ τ+1`. -/
theorem word_modEq_of_le {x a τ σ : ℕ} (h : x ≡ a [MOD 2 ^ (τ + 1)])
    (hσ : σ ≤ τ + 1) :
    x ≡ a [MOD 2 ^ σ] :=
  h.of_dvd (pow_dvd_pow 2 hσ)

/-- Beta mod 8: for `beta d = 5 * 3^d - 1`, `beta d % 8` is `4` for
even `d` and `6` for odd `d` (exact computation via `3^2 ≡ 1 [MOD 8]`). -/
theorem beta_mod_eight_even (k : ℕ) : (5 * 3 ^ (2 * k) - 1) % 8 = 4 := by
  have h1 : 3 ^ (2 * k) % 8 = 1 := by
    have h : (3 ^ 2 : ℕ) ≡ 1 [MOD 8] := rfl
    have hmod : (3 ^ 2) ^ k ≡ 1 [MOD 8] := by simpa using h.pow k
    rw [pow_mul]
    exact hmod
  have h2 : 5 * 3 ^ (2 * k) % 8 = 5 := by
    rw [Nat.mul_mod, h1]
  omega

theorem beta_mod_eight_odd (k : ℕ) : (5 * 3 ^ (2 * k + 1) - 1) % 8 = 6 := by
  have h1 : 3 ^ (2 * k + 1) % 8 = 3 := by
    rw [pow_succ, Nat.mul_mod]
    have h2 : 3 ^ (2 * k) % 8 = 1 := by
      have h : (3 ^ 2 : ℕ) ≡ 1 [MOD 8] := rfl
      have hmod : (3 ^ 2) ^ k ≡ 1 [MOD 8] := by simpa using h.pow k
      rw [pow_mul]
      exact hmod
    rw [h2]
  have h2 : 5 * 3 ^ (2 * k + 1) % 8 = 7 := by
    rw [Nat.mul_mod, h1]
  omega

/-- Bounded-height evasion conditional: given the explicit Yu-type
hypothesis that every bounded-height candidate has height at most
`bound`, and evasive means height above `bound`, no bounded-height
candidate is evasive. Yu is a hypothesis, not an axiom. -/
theorem not_evasive_bounded_height {α : Type*} (height : α → ℝ)
    (bound : ℝ) (yu : ∀ x, height x ≤ bound) (x : α) :
    ¬ bound < height x :=
  not_lt.mpr (yu x)

/-- Peak multiplicity of no-evasive: if no peak is evasive in the sense
that total weight is at most `Cap`, and each of the peaks weighs at
least `base`, then `card * base ≤ Cap`. -/
theorem peakMult_of_no_evasive {α : Type*} (s : Finset α) (f : α → ℕ)
    (base Cap : ℕ) (hbase : ∀ x ∈ s, base ≤ f x)
    (hnoev : ∑ x ∈ s, f x ≤ Cap) :
    s.card * base ≤ Cap := by
  calc s.card * base = ∑ _x ∈ s, base := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ x ∈ s, f x := Finset.sum_le_sum hbase
    _ ≤ Cap := hnoev

end CollatzConjecture.V2WordEvasion
