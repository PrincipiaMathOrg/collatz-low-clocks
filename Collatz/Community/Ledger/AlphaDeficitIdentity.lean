import Mathlib

namespace CollatzConjecture.AlphaDeficitIdentity

/-!
Abstract alpha/deficit identity for a peel sequence. Hypotheses are explicit:
`odd (i+1) = 2^(g (i+1)) * odd i + 3^(i+1)` (equivalently
`odd i = (odd (i+1) - 3^(i+1)) / 2^(g (i+1))`), cumulative gap
`G K = ∑ j ∈ Finset.Icc 1 K, g j` (so `G 0 = 0`),
`S K = ∑ i ∈ Finset.range (K+1), 3^i / 2^(G i)`, `val = 1 - odd 0`.
Sign of `odd i`, the mod-6 value, the terminal-size bound, and any finite
census are explicit hypotheses, not derived here. No Collatz instantiation;
the rigid-exclusion consumer and `noDivergentOrbit` remain unproved.
-/

open Finset

variable (odd : ℕ → ℚ) (g : ℕ → ℕ)

def G (K : ℕ) : ℕ := ∑ j ∈ Finset.Icc 1 K, g j

def S (K : ℕ) : ℚ := ∑ i ∈ Finset.range (K + 1), 3 ^ i / 2 ^ (G g i)

theorem G_zero : G g 0 = 0 := by simp [G]

theorem G_succ (K : ℕ) : G g (K + 1) = G g K + g (K + 1) := by
  unfold G
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ K + 1)]

theorem S_succ (K : ℕ) :
    S g (K + 1) = S g K + 3 ^ (K + 1) / 2 ^ (G g (K + 1)) := by
  unfold S
  rw [Finset.sum_range_succ]

/-- Core identity: `val = S K - odd K / 2^(G K)` for all `K`. -/
theorem val_eq (hrec : ∀ i : ℕ, odd (i + 1) = 2 ^ (g (i + 1)) * odd i + 3 ^ (i + 1))
    (K : ℕ) : 1 - odd 0 = S g K - odd K / 2 ^ (G g K) := by
  induction K with
  | zero => simp [S, G]
  | succ K ih =>
    rw [S_succ, G_succ]
    have h2 : (2 : ℚ) ^ (G g K + g (K + 1)) = 2 ^ (G g K) * 2 ^ (g (K + 1)) := by
      rw [pow_add]
    have hne : (2 : ℚ) ^ (G g K) ≠ 0 := by positivity
    have hne2 : (2 : ℚ) ^ (g (K + 1)) ≠ 0 := by positivity
    rw [ih, hrec K, h2]
    field_simp
    ring

/-- Terminal form `S m = val + odd m / 2^(G m)`. -/
theorem S_eq_val_add (hrec : ∀ i : ℕ, odd (i + 1) = 2 ^ (g (i + 1)) * odd i + 3 ^ (i + 1))
    (m : ℕ) : S g m = (1 - odd 0) + odd m / 2 ^ (G g m) := by
  have h := val_eq odd g hrec m
  linarith

/-- Backward recurrence form, as stated in the part. -/
theorem odd_eq_backward (hrec : ∀ i : ℕ, odd (i + 1) = 2 ^ (g (i + 1)) * odd i + 3 ^ (i + 1))
    (i : ℕ) : odd i = (odd (i + 1) - 3 ^ (i + 1)) / 2 ^ (g (i + 1)) := by
  rw [hrec i]
  field_simp
  ring

/-- Sign conclusion under the explicit sign hypothesis, and `val ≡ 4 [ZMOD 6]`
under the explicit congruence hypothesis on an integer-valued `odd 0`. -/
theorem sign_and_mod {m : ℕ} (hsign : ∀ i : ℕ, i < m → odd i < 0)
    {o0 : ℤ} (_ho0 : odd 0 = o0) (hmod : o0 % 6 = -3 % 6) :
    (∀ i : ℕ, i < m → odd i < 0) ∧ (1 - o0) % 6 = 4 := by
  refine ⟨hsign, ?_⟩
  omega

/-- Deficit terms: `3^i / 2^(G i) = 2^(i * log₂3 - G i)` in real form,
so `alpha := ∑ i ≤ m, 2^(D i) = S m` where `D i = i * log₂3 - G i`. -/
theorem deficit_term (i : ℕ) :
    (3 : ℝ) ^ i / 2 ^ (G g i) = Real.rpow 2 (i * Real.logb 2 3 - G g i) := by
  have hsub : Real.rpow 2 (i * Real.logb 2 3 - G g i)
      = Real.rpow 2 (i * Real.logb 2 3) / 2 ^ (G g i) := by
    have h := Real.rpow_sub (by norm_num : (0:ℝ) < 2) (i * Real.logb 2 3) (G g i)
    rwa [Real.rpow_natCast] at h
  have hlog : Real.rpow 2 (Real.logb 2 ((3 : ℝ) ^ i)) = (3 : ℝ) ^ i :=
    Real.rpow_logb (by norm_num) (by norm_num) (by positivity)
  rw [hsub, show (i : ℝ) * Real.logb 2 3 = Real.logb 2 (3 ^ i) by
    rw [Real.logb_pow], hlog]

/-- Deficit bounds. `Dmax` is a real bound attained at some `i₀ ≤ m`
(`2^Dmax = 3^i₀ / 2^(G i₀)` and every term `≤ 2^Dmax`), the terminal
term satisfies `odd m / 2^(G m) ≤ 3/4 * 2^Dmax`, and `0 < odd m`.
Then `2^Dmax / 4 ≤ val < (m+1) * 2^Dmax` (upper via `val < S m`). -/
theorem deficit_bounds (hrec : ∀ i : ℕ, odd (i + 1) = 2 ^ (g (i + 1)) * odd i + 3 ^ (i + 1))
    {m i₀ : ℕ} (hi₀ : i₀ ≤ m) {Dmax : ℚ}
    (hatt : 3 ^ i₀ / 2 ^ (G g i₀) = Dmax)
    (hterm : ∀ i : ℕ, i ≤ m → 3 ^ i / 2 ^ (G g i) ≤ Dmax)
    (_hpos : 0 < Dmax)
    (hoddm : 0 < odd m)
    (hterminal : odd m / 2 ^ (G g m) ≤ 3 / 4 * Dmax) :
    Dmax / 4 ≤ 1 - odd 0 ∧ 1 - odd 0 < (m + 1) * Dmax := by
  have hval := val_eq odd g hrec m
  have hSge : Dmax ≤ S g m := by
    unfold S
    rw [← hatt]
    apply Finset.single_le_sum (f := fun i => 3 ^ i / 2 ^ (G g i))
    · intro i _
      positivity
    · simp [hi₀]
  have hSle : S g m ≤ (m + 1) * Dmax := by
    unfold S
    calc (∑ i ∈ Finset.range (m + 1), 3 ^ i / 2 ^ (G g i))
        ≤ ∑ _i ∈ Finset.range (m + 1), Dmax := by
          apply Finset.sum_le_sum
          intro i hi
          exact hterm i (by simp at hi; omega)
      _ = (m + 1) * Dmax := by simp
  have htermpos : 0 < odd m / 2 ^ (G g m) := by positivity
  constructor <;> linarith

end CollatzConjecture.AlphaDeficitIdentity
