import Mathlib
import Collatz.Community.Ledger.CycleHarmonic

/-!
# Strictly convex three-level cycles: m ≥ (3K² − K)/8 and 0 < K(S − K log₂3) < 8K/(3 ln2 (3K−1))

critic-240 item 1 (lean-95). A strictly convex three-level cycle has sorted lifts
`Y₀ = 4m < Y₁ < …`, extended by `Y_{j+K} = 2Y_j`, with second differences
`E_j = Y_{j+2} − 2Y_{j+1} + Y_j ≥ 1` for every `j < K` (wrap included).

* `two_mul_Y0_ge` (combinatorial core): only `Y_K = 2Y₀`, `Y_{K+1} = 2Y₁` and `E_j ≥ 1` (`j < K`)
  are used, and they give `3K² − K ≤ 2Y₀`. In particular `D₀ = Y₁ − Y₀ ≥ K` (`K_le_D0`).
* `eight_m_ge`: with `Y₀ = 4m`, `3K² − K ≤ 8m`.
* `lambda_lt_of_floor`: for an integral cycle word `w` (K = |w| odd steps, S = Σw halvings) whose
  odd points (`phaseHeight`) are all `≥ m`, `Λ = S ln2 − K ln3 < K/(3m)` (classical, from the
  product formula `CycleHarmonic.phase_log_identity`), and `0 < Λ`.
* `convex_three_level_window`: if moreover some `Y` with `Y₀ = 4m` satisfies the convexity data,
  then `0 < K(S − K log₂3) < 8K/(3 ln2 (3K−1))` (→ 8/(9 ln2) ≈ 1.2824).
  Only `m ≤` every odd point is used (the lifts themselves need not be tied to the cycle).
-/

namespace CollatzConjecture.ConvexThreeLevelFloor

open BinaryAlphabet

/-- Partial-sum induction: `D_n ≥ D₀ + n` and `2(Y_n − Y₀) ≥ 2nD₀ + n(n−1)` for `n ≤ K`. -/
theorem convex_partial (K : ℕ) (Y : ℕ → ℤ)
    (hE : ∀ j < K, 1 ≤ Y (j + 2) - 2 * Y (j + 1) + Y j) :
    ∀ n ≤ K, Y 1 - Y 0 + n ≤ Y (n + 1) - Y n ∧
      2 * n * (Y 1 - Y 0) + (n : ℤ) * (n - 1) ≤ 2 * (Y n - Y 0) := by
  intro n
  induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro hn
    obtain ⟨h1, h2⟩ := ih (by omega)
    have he := hE n (by omega)
    push_cast
    constructor
    · have : Y (n + 1 + 1) = Y (n + 2) := rfl
      rw [this]; linarith
    · nlinarith

/-- Strict convexity on one period forces `D₀ = Y₁ − Y₀ ≥ K`. -/
theorem K_le_D0 (K : ℕ) (Y : ℕ → ℤ) (hK : Y K = 2 * Y 0) (hK1 : Y (K + 1) = 2 * Y 1)
    (hE : ∀ j < K, 1 ≤ Y (j + 2) - 2 * Y (j + 1) + Y j) :
    (K : ℤ) ≤ Y 1 - Y 0 := by
  have h := (convex_partial K Y hE K le_rfl).1
  rw [hK, hK1] at h
  linarith

/-- **Combinatorial core.** `3K² − K ≤ 2Y₀`. -/
theorem two_mul_Y0_ge (K : ℕ) (Y : ℕ → ℤ) (hK : Y K = 2 * Y 0) (hK1 : Y (K + 1) = 2 * Y 1)
    (hE : ∀ j < K, 1 ≤ Y (j + 2) - 2 * Y (j + 1) + Y j) :
    3 * (K : ℤ) ^ 2 - K ≤ 2 * Y 0 := by
  have hD := K_le_D0 K Y hK hK1 hE
  have h := (convex_partial K Y hE K le_rfl).2
  rw [hK] at h
  have hK0 : (0 : ℤ) ≤ K := by positivity
  nlinarith

/-- With `Y₀ = 4m`: `m ≥ (3K² − K)/8`. -/
theorem eight_m_ge (K : ℕ) (m : ℤ) (Y : ℕ → ℤ) (h0 : Y 0 = 4 * m)
    (hK : Y K = 2 * Y 0) (hK1 : Y (K + 1) = 2 * Y 1)
    (hE : ∀ j < K, 1 ≤ Y (j + 2) - 2 * Y (j + 1) + Y j) :
    3 * (K : ℤ) ^ 2 - K ≤ 8 * m := by
  have := two_mul_Y0_ge K Y hK hK1 hE
  linarith

/-- Classical size bound: if every odd point of the integral cycle `w` is `≥ m > 0`, then
`0 < Λ = S ln2 − K ln3 < K/(3m)`. -/
theorem lambda_lt_of_floor (w : List ℕ) (hd : 0 < cycleDenominator w)
    (hi : (cycleRoot w).den = 1) (m : ℕ) (hm : 0 < m) (hfl : ∀ i, m ≤ phaseHeight w i) :
    0 < (w.sum : ℝ) * Real.log 2 - (w.length : ℝ) * Real.log 3 ∧
    (w.sum : ℝ) * Real.log 2 - (w.length : ℝ) * Real.log 3 < (w.length : ℝ) / (3 * m) := by
  have hw : w ≠ [] := by rintro rfl; simp [cycleDenominator] at hd
  have : Nonempty (Fin w.length) := ⟨⟨0, List.length_pos_iff.mpr hw⟩⟩
  rw [CycleHarmonic.phase_log_identity w hd hi]
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  constructor
  · apply Finset.sum_pos _ Finset.univ_nonempty
    intro i _
    apply Real.log_pos
    have hx : (0 : ℝ) < phaseHeight w i := by exact_mod_cast phaseHeight_pos w hd i
    have : (0 : ℝ) < 1 / (3 * (phaseHeight w i : ℝ)) := by positivity
    linarith
  · calc
      _ < ∑ _i : Fin w.length, (1 / 3 : ℝ) * (m : ℝ)⁻¹ := by
        apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
        intro i _
        have hpos := phaseHeight_pos w hd i
        refine lt_of_lt_of_le (CycleHarmonic.log_multiplier_lt _ hpos) ?_
        have : (m : ℝ) ≤ phaseHeight w i := by exact_mod_cast hfl i
        gcongr
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp

/-- Real-number step: `3K² − K ≤ 8m`, `0 < Λ < K/(3m)` give `Λ < 8/(3(3K−1))`. -/
theorem lambda_lt_of_eight_m (K m Λ : ℝ) (hK : 1 ≤ K) (h8 : 3 * K ^ 2 - K ≤ 8 * m)
    (hΛ : 0 < Λ) (hlt : Λ < K / (3 * m)) : Λ < 8 / (3 * (3 * K - 1)) := by
  have hm : 0 < m := by nlinarith
  have h3K : 0 < 3 * K - 1 := by linarith
  rw [lt_div_iff₀ (by positivity)] at hlt
  rw [lt_div_iff₀ (by positivity)]
  -- Λ·(3K−1)·3·K ≤ Λ·3·8m < 8K
  have : Λ * (3 * K ^ 2 - K) ≤ Λ * (8 * m) := mul_le_mul_of_nonneg_left h8 hΛ.le
  nlinarith

/-- **critic-240 item 1.** A strictly convex three-level integral cycle (`K = |w|`, `S = Σw`,
odd points all `≥ m`, lifts `Y` with `Y₀ = 4m`, `Y_K = 2Y₀`, `Y_{K+1} = 2Y₁`, `E_j ≥ 1` for `j < K`)
satisfies `0 < K(S − K log₂3) < 8K/(3 ln2 (3K−1))`. -/
theorem convex_three_level_window (w : List ℕ) (hd : 0 < cycleDenominator w)
    (hi : (cycleRoot w).den = 1) (m : ℕ) (hfl : ∀ i, m ≤ phaseHeight w i)
    (Y : ℕ → ℤ) (h0 : Y 0 = 4 * m) (hK : Y w.length = 2 * Y 0)
    (hK1 : Y (w.length + 1) = 2 * Y 1)
    (hE : ∀ j < w.length, 1 ≤ Y (j + 2) - 2 * Y (j + 1) + Y j) :
    0 < (w.length : ℝ) * (w.sum - w.length * Real.logb 2 3) ∧
    (w.length : ℝ) * (w.sum - w.length * Real.logb 2 3) <
      8 * w.length / (3 * Real.log 2 * (3 * w.length - 1)) := by
  set K := w.length with hKdef
  have hw : w ≠ [] := by rintro rfl; simp [cycleDenominator] at hd
  have hK1' : 1 ≤ K := List.length_pos_iff.mpr hw
  have h8 := eight_m_ge K m Y h0 hK hK1 hE
  have h8R : 3 * (K : ℝ) ^ 2 - K ≤ 8 * m := by exact_mod_cast h8
  have hKR : (1 : ℝ) ≤ K := by exact_mod_cast hK1'
  have hm : 0 < m := by
    have : (0 : ℝ) < m := by nlinarith
    exact_mod_cast this
  obtain ⟨hpos, hlt⟩ := lambda_lt_of_floor w hd hi m hm hfl
  have hL := lambda_lt_of_eight_m K m _ hKR h8R hpos hlt
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have heq : (K : ℝ) * (w.sum - K * Real.logb 2 3) =
      K * ((w.sum : ℝ) * Real.log 2 - K * Real.log 3) / Real.log 2 := by
    rw [Real.logb]; field_simp
  rw [heq]
  have hK0 : (0 : ℝ) < K := by linarith
  constructor
  · positivity
  · rw [div_lt_iff₀ hl2]
    have h3 : 0 < 3 * (K : ℝ) - 1 := by linarith
    calc (K : ℝ) * ((w.sum : ℝ) * Real.log 2 - K * Real.log 3)
        < K * (8 / (3 * (3 * K - 1))) := mul_lt_mul_of_pos_left hL hK0
      _ = 8 * K / (3 * Real.log 2 * (3 * K - 1)) * Real.log 2 := by
        field_simp

end CollatzConjecture.ConvexThreeLevelFloor
