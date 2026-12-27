import Mathlib.Tactic

/-!
Conditional interfaces for the periodic-`d` supersolution / Cesàro defect
formalization (part `lean-73d9e8cbf3b6`, notes `n-fdae1e8899`,
`n-2061c2bdc1`).

Everything outside Lean is an explicit hypothesis: the one-step
supersolution bound `T h ≤ λ h` on the lift constraints, and the
operator action `Tbar R_j = R_{j+1}`.  No existence of a supersolution,
no bound `λ_K ≤ 2.25 + C/K`, and no callback is proved here.
-/

namespace PeriodicSupersolutionCesaro

/-- Supersolution implication, pointwise form: if the initial profile is
bounded by `U` and each step multiplies the bound by at most `λ ≥ 0`
(the formal content of `T h ≤ λ h` with `h ∈ [1, U]`), then
`F s x ≤ U * λ ^ s` for every `s` and every state `x`.  In particular
`sup_x F s x ≤ U * λ ^ s` wherever that supremum is taken. -/
theorem supersolution_bound {α : Type*} {F : ℕ → α → ℝ} {lam U : ℝ}
    (hlam : 0 ≤ lam) (h0 : ∀ x, F 0 x ≤ U)
    (hstep : ∀ s x, F (s + 1) x ≤ lam * F s x) :
    ∀ s x, F s x ≤ U * lam ^ s := by
  intro s
  induction s with
  | zero => intro x; simpa using h0 x
  | succ s ih =>
      intro x
      calc F (s + 1) x ≤ lam * F s x := hstep s x
        _ ≤ lam * (U * lam ^ s) := by
            exact mul_le_mul_of_nonneg_left (ih x) hlam
        _ = U * lam ^ (s + 1) := by ring

/-- The rescaled profile `R_j = F_j / 2.25 ^ j`, with `2.25 = 9 / 4`. -/
noncomputable def rescaled (F : ℕ → ℝ) (j : ℕ) : ℝ := F j / (9 / 4 : ℝ) ^ j

/-- `R_0 = 1` when the initial profile value is `1`. -/
theorem rescaled_zero {F : ℕ → ℝ} (hF : F 0 = 1) : rescaled F 0 = 1 := by
  simp [rescaled, hF]

/-- Shifted partial sums telescope against the unshifted ones. -/
theorem sum_range_succ_eq (R : ℕ → ℝ) (K : ℕ) :
    (∑ j ∈ Finset.range K, R (j + 1))
      = (∑ j ∈ Finset.range K, R j) - R 0 + R K := by
  induction K with
  | zero => simp
  | succ K ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
      ring

/-- Cesàro defect identity: for `g_K = (1 / K) * ∑_{j < K} R_j`, the
shifted average `(1 / K) * ∑_{j < K} R_{j+1}` (the formal content of
`Tbar g_K` under `Tbar R_j = R_{j+1}`) equals `g_K + (R_K - R_0) / K`,
and hence `g_K + (R_K - 1) / K` when `R_0 = 1`. -/
theorem cesaro_defect (R : ℕ → ℝ) {K : ℕ} (hK : K ≠ 0) :
    (∑ j ∈ Finset.range K, R (j + 1)) / K
      = (∑ j ∈ Finset.range K, R j) / K + (R K - R 0) / K := by
  rw [sum_range_succ_eq]
  field_simp
  ring

theorem cesaro_defect_of_R_zero_eq_one (R : ℕ → ℝ) {K : ℕ} (hK : K ≠ 0)
    (hR : R 0 = 1) :
    (∑ j ∈ Finset.range K, R (j + 1)) / K
      = (∑ j ∈ Finset.range K, R j) / K + (R K - 1) / K := by
  rw [cesaro_defect R hK, hR]

/-- Operator form: if `Tbar` sends the Cesàro average `g_K` to the
shifted average (explicit hypothesis packaging `Tbar R_j = R_{j+1}`
plus linearity of `Tbar` on the average), then
`Tbar g_K = g_K + (R_K - 1) / K`. -/
theorem tbar_cesaro_defect {Tbar : ℝ → ℝ} (R : ℕ → ℝ) {K : ℕ} (hK : K ≠ 0)
    (hR : R 0 = 1)
    (hT : Tbar ((∑ j ∈ Finset.range K, R j) / K)
      = (∑ j ∈ Finset.range K, R (j + 1)) / K) :
    Tbar ((∑ j ∈ Finset.range K, R j) / K)
      = (∑ j ∈ Finset.range K, R j) / K + (R K - 1) / K := by
  rw [hT, cesaro_defect_of_R_zero_eq_one R hK hR]

end PeriodicSupersolutionCesaro
