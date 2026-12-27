import Mathlib

namespace CollatzConjecture.DefectRecursion

/-- Abstract core for lean-44f99ae53323.
Defect recursion `W (j+1) = (3/2) * W j + D j` over `ℚ`, where
`D j` stands for `∑ s, D_s (beta j)`.  Formalized:
* closed form `W tau = (3/2)^tau * W 0 + ∑ j < tau, (3/2)^(tau-1-j) * D j`;
* if every defect vanishes (the `nu = 0` case, as an explicit
  hypothesis), `W tau = (3/2)^tau * W 0`;
* growth bound: if `0 ≤ W j` and `D j ≤ eps * W j` for all `j`,
  then `W tau ≤ (3/2 + eps)^tau * W 0`;
* numeric instance `eps ≤ 37/1000`: growth factor at most
  `1537/1000` per step.
The averaged-lift Perron equation identifying `D`, the bound
`∑ D_s^+ ≤ eps * W_j` in situ, `min nondead phi ≥ c > 0`, and the
passage to `P_tau ≤ C * tau * exp (0.43 * tau)` are explicit
unproved links, not established here. -/

theorem closed_form {W D : ℕ → ℚ}
    (hrec : ∀ j, W (j + 1) = (3 / 2) * W j + D j) (tau : ℕ) :
    W tau = (3 / 2) ^ tau * W 0
      + ∑ j ∈ Finset.range tau, (3 / 2) ^ (tau - 1 - j) * D j := by
  induction tau with
  | zero => simp
  | succ n ih =>
    rw [hrec n, ih]
    rw [Finset.sum_range_succ]
    have hterm : ∀ j ∈ Finset.range n,
        (3 / 2 : ℚ) * ((3 / 2) ^ (n - 1 - j) * D j)
          = (3 / 2) ^ (n + 1 - 1 - j) * D j := by
      intro j hj
      have hjn : j < n := Finset.mem_range.mp hj
      have : n + 1 - 1 - j = (n - 1 - j) + 1 := by omega
      rw [this, pow_succ]
      ring
    have hlast : (3 / 2 : ℚ) ^ (n + 1 - 1 - n) * D n = D n := by
      simp
    rw [mul_add, Finset.mul_sum, Finset.sum_congr rfl hterm, hlast,
      pow_succ]
    ring

theorem eq_of_defect_zero {W D : ℕ → ℚ}
    (hrec : ∀ j, W (j + 1) = (3 / 2) * W j + D j)
    (hD : ∀ j, D j = 0) (tau : ℕ) :
    W tau = (3 / 2) ^ tau * W 0 := by
  rw [closed_form hrec tau]
  simp [hD]

theorem growth_bound {W D : ℕ → ℚ} {eps : ℚ}
    (hrec : ∀ j, W (j + 1) = (3 / 2) * W j + D j)
    (hW : ∀ j, 0 ≤ W j) (hD : ∀ j, D j ≤ eps * W j)
    (heps : 0 ≤ eps) (tau : ℕ) :
    W tau ≤ (3 / 2 + eps) ^ tau * W 0 := by
  induction tau with
  | zero => simp
  | succ n ih =>
    have hfactor : (0 : ℚ) ≤ 3 / 2 + eps := by linarith
    calc W (n + 1) = (3 / 2) * W n + D n := hrec n
      _ ≤ (3 / 2) * W n + eps * W n := by
          linarith [hD n]
      _ = (3 / 2 + eps) * W n := by ring
      _ ≤ (3 / 2 + eps) * ((3 / 2 + eps) ^ n * W 0) := by
          apply mul_le_mul_of_nonneg_left ih hfactor
      _ = (3 / 2 + eps) ^ (n + 1) * W 0 := by
          rw [pow_succ]
          ring

theorem growth_bound_numeric {W D : ℕ → ℚ} {eps : ℚ}
    (hrec : ∀ j, W (j + 1) = (3 / 2) * W j + D j)
    (hW : ∀ j, 0 ≤ W j) (hD : ∀ j, D j ≤ eps * W j)
    (heps : 0 ≤ eps) (heps' : eps ≤ 37 / 1000) (tau : ℕ) :
    W tau ≤ (1537 / 1000 : ℚ) ^ tau * W 0 := by
  have h1 := growth_bound hrec hW hD heps tau
  have hbase : (3 / 2 : ℚ) + eps ≤ 1537 / 1000 := by linarith
  have hpow : (3 / 2 + eps) ^ tau ≤ (1537 / 1000 : ℚ) ^ tau :=
    pow_le_pow_left₀ (by linarith) hbase tau
  calc W tau ≤ (3 / 2 + eps) ^ tau * W 0 := h1
    _ ≤ (1537 / 1000 : ℚ) ^ tau * W 0 :=
        mul_le_mul_of_nonneg_right hpow (hW 0)

end CollatzConjecture.DefectRecursion
