import Mathlib

/-!
Abstract word intercept bound and non-identity join clock bound
(n-3624ededa5 / n-5273661495). Abstract-conditional only: no Step or
S-membership claim.
-/

namespace WordInterceptJoinBound

/-- Intercept recursion bound: starting at 0, each step either keeps `C`
or maps it to `3 * C + 2 ^ s`; then `0 ≤ C p ≤ 3 ^ p - 2 ^ p`. -/
theorem intercept_bound (C : ℕ → ℤ) (h0 : C 0 = 0)
    (hstep : ∀ s, C (s + 1) = C s ∨ C (s + 1) = 3 * C s + 2 ^ s) :
    ∀ p, 0 ≤ C p ∧ C p ≤ 3 ^ p - 2 ^ p := by
  intro p
  induction p with
  | zero => simp [h0]
  | succ s ih =>
    obtain ⟨hlo, hhi⟩ := ih
    have h2s : (0 : ℤ) ≤ 2 ^ s := by positivity
    have h3s : (0 : ℤ) ≤ 3 ^ s := by positivity
    rcases hstep s with h | h
    · rw [h]
      constructor
      · exact hlo
      · have hle : (3 : ℤ) ^ s - 2 ^ s ≤ 3 ^ (s + 1) - 2 ^ (s + 1) := by
          rw [pow_succ, pow_succ]
          linarith
        exact le_trans hhi hle
    · rw [h]
      constructor
      · have : (0 : ℤ) ≤ 3 * C s + 2 ^ s := by linarith
        exact this
      · rw [pow_succ, pow_succ]
        linarith

/-- Non-identity join bound: a nonzero integer bracket has absolute
value at least 1, so `|u|` is bounded by the intercept terms. -/
theorem join_bound (p q d1 d2 delta : ℕ) (B D u : ℤ)
    (hB : |B| ≤ 3 ^ p) (hD : |D| ≤ 3 ^ q)
    (heq : (3 ^ (d1 + delta) * u + B) * 2 ^ q = (3 ^ d2 * u + D) * 2 ^ p)
    (hne : (3 : ℤ) ^ (d1 + delta) * 2 ^ q ≠ 3 ^ d2 * 2 ^ p) :
    |u| ≤ 3 ^ q * 2 ^ p + 3 ^ p * 2 ^ q := by
  set K : ℤ := 3 ^ (d1 + delta) * 2 ^ q - 3 ^ d2 * 2 ^ p with hK
  have hKne : K ≠ 0 := sub_ne_zero.mpr hne
  have hK1 : 1 ≤ |K| := Int.one_le_abs hKne
  have hident : u * K = D * 2 ^ p - B * 2 ^ q := by
    rw [hK]
    linarith [heq]
  have habs : |u| * |K| ≤ 3 ^ q * 2 ^ p + 3 ^ p * 2 ^ q := by
    have h1 : |u * K| = |D * 2 ^ p - B * 2 ^ q| := by rw [hident]
    have h2 : |D * 2 ^ p - B * 2 ^ q| ≤ |D| * 2 ^ p + |B| * 2 ^ q := by
      calc |D * 2 ^ p - B * 2 ^ q|
          ≤ |D * 2 ^ p| + |B * 2 ^ q| := abs_sub _ _
        _ = |D| * 2 ^ p + |B| * 2 ^ q := by
            rw [abs_mul, abs_mul, abs_pow, abs_pow]
            norm_num
    have h3 : |D| * 2 ^ p ≤ 3 ^ q * 2 ^ p :=
      mul_le_mul_of_nonneg_right hD (by positivity)
    have h4 : |B| * 2 ^ q ≤ 3 ^ p * 2 ^ q :=
      mul_le_mul_of_nonneg_right hB (by positivity)
    rw [abs_mul] at h1
    linarith
  have hu : |u| ≤ |u| * |K| := by
    nth_rewrite 1 [← mul_one |u|]
    exact mul_le_mul_of_nonneg_left hK1 (abs_nonneg u)
  exact le_trans hu habs

#print axioms intercept_bound
#print axioms join_bound

end WordInterceptJoinBound
