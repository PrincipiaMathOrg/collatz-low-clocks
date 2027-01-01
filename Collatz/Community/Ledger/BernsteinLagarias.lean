import Mathlib

/-!
# Exact partial Bernstein–Lagarias rational identity (Syracuse orbits)

Part `lean-36d8ea28f50a`.  For a Syracuse orbit segment
`x_0, ..., x_k` with `(x_{i+1}, a_i) = syracuseStep x_i`,
`A = ∑ i < k, a_i` and `d_i = ∑ j < i, a_j`, the exact identity

  `x_0 + ∑ i < k, 2^(d_i) / 3^(i+1) = 2^A * x_k / 3^k`

holds in `ℚ`.  This isolates the archimedean, 2-adic and 3-adic
valuations of `α_k = x_0 + S_k(a)` along any Syracuse orbit,
supporting the `noDivergentOrbit` analysis (note `n-55cb0f855d`).
Supporting lemma only; `noDivergentOrbit` is not proved here.
Collatz is not proved.
-/

namespace BernsteinLagarias

/-- One Syracuse step: divide `3x + 1` by its full 2-adic factor. -/
def syracuseStep (x : ℕ) : ℕ × ℕ :=
  let y := 3 * x + 1
  let a := padicValNat 2 y
  (y / 2 ^ a, a)

/-- The defining relation of a Syracuse step:
`3 * x + 1 = 2 ^ a * x'` where `(x', a) = syracuseStep x`. -/
theorem syracuseStep_rel (x : ℕ) :
    3 * x + 1 = 2 ^ (syracuseStep x).2 * (syracuseStep x).1 := by
  unfold syracuseStep
  simp only []
  have hy : 3 * x + 1 ≠ 0 := by omega
  have hdvd : 2 ^ padicValNat 2 (3 * x + 1) ∣ 3 * x + 1 := by
    exact (padicValNat_dvd_iff (padicValNat 2 (3 * x + 1)) (3 * x + 1)).mpr (Or.inr (by simp [padicValNat]))
  exact (Nat.mul_div_cancel' hdvd).symm

/-- Exact partial Bernstein–Lagarias identity along a Syracuse
orbit segment, stated for sequences `x a : ℕ → ℕ` satisfying
`(x (i+1), a i) = syracuseStep (x i)` for every `i`. -/
theorem bernstein_lagarias (x a : ℕ → ℕ)
    (hstep : ∀ i, (x (i + 1), a i) = syracuseStep (x i)) (k : ℕ) :
    (x 0 : ℚ) +
        ∑ i ∈ Finset.range k,
          (2 : ℚ) ^ (∑ j ∈ Finset.range i, a j) / (3 : ℚ) ^ (i + 1) =
      (2 : ℚ) ^ (∑ i ∈ Finset.range k, a i) * (x k : ℚ) / (3 : ℚ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hrel : 3 * x k + 1 = 2 ^ a k * x (k + 1) := by
        have h := syracuseStep_rel (x k)
        have hstepk := hstep k
        have h1 : (syracuseStep (x k)).1 = x (k + 1) := by
          rw [← hstepk]
        have h2 : (syracuseStep (x k)).2 = a k := by
          rw [← hstepk]
        rw [h1, h2] at h
        exact h
      have hrelQ : (3 : ℚ) * x k + 1 = (2 : ℚ) ^ a k * x (k + 1) := by
        exact_mod_cast hrel
      have hmid : (2 : ℚ) ^ (∑ i ∈ Finset.range k, a i) * (x k : ℚ) /
            (3 : ℚ) ^ k +
          (2 : ℚ) ^ (∑ j ∈ Finset.range k, a j) / (3 : ℚ) ^ (k + 1) =
          (2 : ℚ) ^ (∑ i ∈ Finset.range k, a i) *
            ((2 : ℚ) ^ a k * x (k + 1)) / (3 : ℚ) ^ (k + 1) := by
        rw [← hrelQ]
        field_simp
        ring
      calc (x 0 : ℚ) +
              ∑ i ∈ Finset.range (k + 1),
                (2 : ℚ) ^ (∑ j ∈ Finset.range i, a j) / (3 : ℚ) ^ (i + 1)
          = ((x 0 : ℚ) +
              ∑ i ∈ Finset.range k,
                (2 : ℚ) ^ (∑ j ∈ Finset.range i, a j) / (3 : ℚ) ^ (i + 1)) +
              (2 : ℚ) ^ (∑ j ∈ Finset.range k, a j) / (3 : ℚ) ^ (k + 1) := by
            rw [Finset.sum_range_succ]
            ring
        _ = (2 : ℚ) ^ (∑ i ∈ Finset.range k, a i) * (x k : ℚ) /
              (3 : ℚ) ^ k +
              (2 : ℚ) ^ (∑ j ∈ Finset.range k, a j) / (3 : ℚ) ^ (k + 1) := by
            rw [ih]
        _ = (2 : ℚ) ^ (∑ i ∈ Finset.range k, a i) *
              ((2 : ℚ) ^ a k * x (k + 1)) / (3 : ℚ) ^ (k + 1) := hmid
        _ = (2 : ℚ) ^ (∑ i ∈ Finset.range (k + 1), a i) *
              (x (k + 1) : ℚ) / (3 : ℚ) ^ (k + 1) := by
            rw [Finset.sum_range_succ, pow_add]
            ring

end BernsteinLagarias
