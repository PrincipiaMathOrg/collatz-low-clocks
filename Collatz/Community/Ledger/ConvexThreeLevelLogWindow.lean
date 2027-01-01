import Mathlib
import Collatz.Community.Ledger.ConvexThreeLevelFloor

/-!
# Strictly convex three-level cycles: δ = K(S − K log₂3) < (4/(3 ln2))·ln((5K−2)/(3K−2))

critic-244 ("Lean" bullet), lean-96. Sharpens `ConvexThreeLevelFloor.convex_three_level_window`
(δ < 8K/(3 ln2 (3K−1)) → 1.2824) to δ < (4/(3 ln2))·ln((5K−2)/(3K−2)) → (4/(3 ln2))·ln(5/3) ≈ 0.9826.

Inputs (setting of critic-240 / Part 33, longshot-U2): the lifts are `Y = F·x` with `F ∈ {1,2,4}`, one
lift per odd point, so the hypothesis is a bijection `σ` from odd points to lift indices with
`Y_{σ(i)} ≤ 4·x_i`. Convexity (`Y_K = 2Y₀`, `Y_{K+1} = 2Y₁`, `E_j ≥ 1` for `j < K`) gives the profile
`2Y_j ≥ K(3K − 1 + 2j)` (`two_mul_Y_ge`). The product formula
`Λ = Σ log(1 + 1/(3x_i)) < Σ 1/(3x_i) ≤ Σ_j 4/(3Y_j)` and the midpoint bound
`2/t ≤ log(t+1) − log(t−1)` (`two_div_le_log_sub_log`) telescope to
`3K·Λ < 4(log(5K−2) − log(3K−2))` (`three_mul_lambda_lt`).
No lower bound `m` on the odd points is needed.

Corollary: K = 29, 94, 253 are excluded (`not_convex_29/94/253`) by exact integer comparisons
`3^{3K²}(5K−2)^4 ≤ 2^{3K·S₀}(3K−2)^4`, `S₀ = ⌈K log₂3⌉`, checked by `decide +kernel`.
-/

namespace CollatzConjecture.ConvexThreeLevelLogWindow

open BinaryAlphabet CollatzConjecture.ConvexThreeLevelFloor

/-- Midpoint (Hermite–Hadamard) bound for `1/x`: `2/t ≤ log(t+1) − log(t−1)` for `t > 1`. -/
theorem two_div_le_log_sub_log (t : ℝ) (ht : 1 < t) :
    2 / t ≤ Real.log (t + 1) - Real.log (t - 1) := by
  have ha : 0 < (t - 1) / 2 := by linarith
  have h := Real.hasSum_log_one_add_inv ha
  have h0 := le_hasSum h 0 (fun j _ => by positivity)
  have e1 : 2 * ((t - 1) / 2) + 1 = t := by ring
  have e2 : 1 + ((t - 1) / 2)⁻¹ = (t + 1) / (t - 1) := by
    field_simp; ring
  rw [e1, e2, Real.log_div (by linarith) (by linarith)] at h0
  simpa [div_eq_mul_inv] using h0

/-- Convex profile: `2Y_j ≥ K(3K − 1 + 2j)` for `j ≤ K`. -/
theorem two_mul_Y_ge (K : ℕ) (Y : ℕ → ℤ) (hK : Y K = 2 * Y 0) (hK1 : Y (K + 1) = 2 * Y 1)
    (hE : ∀ j < K, 1 ≤ Y (j + 2) - 2 * Y (j + 1) + Y j) (j : ℕ) (hj : j ≤ K) :
    (K : ℤ) * (3 * K - 1 + 2 * j) ≤ 2 * Y j := by
  have hD := K_le_D0 K Y hK hK1 hE
  have h0 := two_mul_Y0_ge K Y hK hK1 hE
  have hp := (convex_partial K Y hE j hj).2
  have hj0 : (0 : ℤ) ≤ j := by positivity
  have hjj : (0 : ℤ) ≤ (j : ℤ) * (j - 1) := by
    rcases Nat.eq_zero_or_pos j with h | h
    · subst h; simp
    · have : (1 : ℤ) ≤ j := by exact_mod_cast h
      nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hD hj0]

/-- Lift sum: strictly convex `Y` on one period satisfies
`Σ_{j<K} 4/(3Y_j) ≤ (4/(3K))·(log(5K−2) − log(3K−2))`. -/
theorem lift_sum_le (K : ℕ) (hK1' : 1 ≤ K) (Y : ℕ → ℤ) (hK : Y K = 2 * Y 0)
    (hK1 : Y (K + 1) = 2 * Y 1) (hE : ∀ j < K, 1 ≤ Y (j + 2) - 2 * Y (j + 1) + Y j) :
    ∑ j : Fin K, (4 : ℝ) / (3 * (Y j : ℝ)) ≤
      (4 / (3 * K)) * (Real.log (5 * K - 2) - Real.log (3 * K - 2)) := by
  have hKR : (1 : ℝ) ≤ K := by exact_mod_cast hK1'
  have hK0 : (0 : ℝ) < K := by linarith
  have hY : ∀ j : ℕ, j < K → (K : ℝ) * (3 * K - 1 + 2 * j) ≤ 2 * (Y j : ℝ) := by
    intro j hj
    have := two_mul_Y_ge K Y hK hK1 hE j hj.le
    exact_mod_cast this
  have step3 : ∑ j : Fin K, (4 : ℝ) / (3 * (Y j : ℝ)) ≤
      ∑ j ∈ Finset.range K, (4 / (3 * K)) *
        (Real.log (3 * K - 2 + 2 * ((j + 1 : ℕ) : ℝ)) - Real.log (3 * K - 2 + 2 * (j : ℝ))) := by
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_le_sum
    intro j _
    have hj := j.isLt
    have hYj := hY j hj
    have hjR : (0 : ℝ) ≤ (j : ℕ) := by positivity
    set t : ℝ := 3 * K - 1 + 2 * ((j : ℕ) : ℝ) with ht
    have ht1 : 1 < t := by linarith
    have hYp : (0 : ℝ) < Y j := by nlinarith
    have hm := two_div_le_log_sub_log t ht1
    have e1 : 3 * (K : ℝ) - 2 + 2 * (((j : ℕ) + 1 : ℕ) : ℝ) = t + 1 := by push_cast; ring
    have e2 : 3 * (K : ℝ) - 2 + 2 * ((j : ℕ) : ℝ) = t - 1 := by ring
    rw [e1, e2]
    calc (4 : ℝ) / (3 * (Y j : ℝ)) ≤ 4 / (3 * K) * (2 / t) := by
          rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
      _ ≤ _ := by gcongr
  have step4 : ∑ j ∈ Finset.range K, (4 / (3 * K)) *
        (Real.log (3 * K - 2 + 2 * ((j + 1 : ℕ) : ℝ)) - Real.log (3 * K - 2 + 2 * (j : ℝ))) =
      (4 / (3 * K)) * (Real.log (5 * K - 2) - Real.log (3 * K - 2)) := by
    rw [← Finset.mul_sum, Finset.sum_range_sub (fun j : ℕ => Real.log (3 * K - 2 + 2 * (j : ℝ)))]
    congr 2
    · congr 1; ring
    · simp
  exact step4 ▸ step3

/-- **Main estimate.** For an integral cycle word `w` (`K = |w|`, `S = Σw`) with strictly convex
lifts `Y` and a bijection `σ` (odd point ↦ lift) with `Y_{σ(i)} ≤ 4·x_i`:
`3K·(S ln2 − K ln3) < 4(log(5K−2) − log(3K−2))`. -/
theorem three_mul_lambda_lt (w : List ℕ) (hd : 0 < cycleDenominator w)
    (hi : (cycleRoot w).den = 1) (Y : ℕ → ℤ) (hK : Y w.length = 2 * Y 0)
    (hK1 : Y (w.length + 1) = 2 * Y 1)
    (hE : ∀ j < w.length, 1 ≤ Y (j + 2) - 2 * Y (j + 1) + Y j)
    (σ : Fin w.length ≃ Fin w.length)
    (hlift : ∀ i, Y (σ i) ≤ 4 * (phaseHeight w i : ℤ)) :
    3 * (w.length : ℝ) * ((w.sum : ℝ) * Real.log 2 - (w.length : ℝ) * Real.log 3) <
      4 * (Real.log (5 * w.length - 2) - Real.log (3 * w.length - 2)) := by
  have hw : w ≠ [] := by rintro rfl; simp [cycleDenominator] at hd
  have hK1' : 1 ≤ w.length := List.length_pos_iff.mpr hw
  have hKR : (1 : ℝ) ≤ w.length := by exact_mod_cast hK1'
  have : Nonempty (Fin w.length) := ⟨⟨0, by omega⟩⟩
  have hYpos : ∀ j : ℕ, j < w.length → (0 : ℝ) < Y j := by
    intro j hj
    have h := two_mul_Y_ge w.length Y hK hK1 hE j hj.le
    have h' : (w.length : ℝ) * (3 * w.length - 1 + 2 * j) ≤ 2 * (Y j : ℝ) := by exact_mod_cast h
    have : (0 : ℝ) ≤ j := by positivity
    nlinarith
  have step1 : (w.sum : ℝ) * Real.log 2 - (w.length : ℝ) * Real.log 3 <
      ∑ i : Fin w.length, (4 : ℝ) / (3 * (Y (σ i) : ℝ)) := by
    rw [CycleHarmonic.phase_log_identity w hd hi]
    apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    intro i _
    have hpos := phaseHeight_pos w hd i
    refine lt_of_lt_of_le (CycleHarmonic.log_multiplier_lt _ hpos) ?_
    have hYi := hYpos (σ i) (σ i).isLt
    have hl : (Y (σ i) : ℝ) ≤ 4 * (phaseHeight w i : ℝ) := by exact_mod_cast hlift i
    have hx : (0 : ℝ) < phaseHeight w i := by exact_mod_cast hpos
    rw [show (1 / 3 : ℝ) * (phaseHeight w i : ℝ)⁻¹ = 4 / (3 * (4 * (phaseHeight w i : ℝ))) by
      field_simp]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  have step2 : ∑ i : Fin w.length, (4 : ℝ) / (3 * (Y (σ i) : ℝ)) =
      ∑ j : Fin w.length, (4 : ℝ) / (3 * (Y j : ℝ)) :=
    Equiv.sum_comp σ (fun j : Fin w.length => (4 : ℝ) / (3 * (Y j : ℝ)))
  have hfin := lt_of_lt_of_le step1 (step2 ▸ lift_sum_le w.length hK1' Y hK hK1 hE)
  have h3K : (0 : ℝ) < 3 * w.length := by positivity
  calc 3 * (w.length : ℝ) * ((w.sum : ℝ) * Real.log 2 - (w.length : ℝ) * Real.log 3)
      < 3 * w.length * ((4 / (3 * w.length)) *
          (Real.log (5 * w.length - 2) - Real.log (3 * w.length - 2))) :=
        mul_lt_mul_of_pos_left hfin h3K
    _ = _ := by field_simp

/-- **critic-244 sharper admissibility.** Strictly convex three-level integral cycle, lifts tied to
odd points by `Y_{σ(i)} ≤ 4 x_i`: `0 < δ = K(S − K log₂3) < (4/(3 ln2))·ln((5K−2)/(3K−2))`. -/
theorem convex_three_level_log_window (w : List ℕ) (hd : 0 < cycleDenominator w)
    (hi : (cycleRoot w).den = 1) (Y : ℕ → ℤ) (hK : Y w.length = 2 * Y 0)
    (hK1 : Y (w.length + 1) = 2 * Y 1)
    (hE : ∀ j < w.length, 1 ≤ Y (j + 2) - 2 * Y (j + 1) + Y j)
    (σ : Fin w.length ≃ Fin w.length)
    (hlift : ∀ i, Y (σ i) ≤ 4 * (phaseHeight w i : ℤ)) :
    0 < (w.length : ℝ) * (w.sum - w.length * Real.logb 2 3) ∧
    (w.length : ℝ) * (w.sum - w.length * Real.logb 2 3) <
      4 / (3 * Real.log 2) *
        Real.log ((5 * w.length - 2) / (3 * w.length - 2)) := by
  have hmain := three_mul_lambda_lt w hd hi Y hK hK1 hE σ hlift
  obtain ⟨hpos, -⟩ := lambda_lt_of_floor w hd hi 1 one_pos (fun i => phaseHeight_pos w hd i)
  set K := w.length with hKdef
  have hw : w ≠ [] := by rintro rfl; simp [cycleDenominator] at hd
  have hK1' : 1 ≤ K := List.length_pos_iff.mpr hw
  have hKR : (1 : ℝ) ≤ K := by exact_mod_cast hK1'
  have hK0 : (0 : ℝ) < K := by linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have heq : (K : ℝ) * (w.sum - K * Real.logb 2 3) =
      K * ((w.sum : ℝ) * Real.log 2 - K * Real.log 3) / Real.log 2 := by
    rw [Real.logb]; field_simp
  rw [heq, Real.log_div (by linarith) (by linarith)]
  constructor
  · positivity
  · rw [div_lt_iff₀ hl2]
    have : 4 / (3 * Real.log 2) * (Real.log (5 * K - 2) - Real.log (3 * K - 2)) * Real.log 2 =
        4 * (Real.log (5 * K - 2) - Real.log (3 * K - 2)) / 3 := by field_simp
    rw [this]
    linarith

/-- Exclusion criterion: if `2^s < 3^K` and `3^{3K²}(5K−2)^4 ≤ 2^{3K(s+1)}(3K−2)^4`, no strictly
convex three-level integral cycle of length `K` exists. (`a = 5K − 2`, `b = 3K − 2`.) -/
theorem not_convex_of_cert (K s a b : ℕ) (ha : a + 2 = 5 * K) (hb : b + 2 = 3 * K)
    (hs : 2 ^ s < 3 ^ K) (hc : 3 ^ (3 * K * K) * a ^ 4 ≤ 2 ^ (3 * K * (s + 1)) * b ^ 4)
    (w : List ℕ) (hd : 0 < cycleDenominator w)
    (hi : (cycleRoot w).den = 1) (hlen : w.length = K) (Y : ℕ → ℤ) (hK : Y w.length = 2 * Y 0)
    (hK1 : Y (w.length + 1) = 2 * Y 1)
    (hE : ∀ j < w.length, 1 ≤ Y (j + 2) - 2 * Y (j + 1) + Y j)
    (σ : Fin w.length ≃ Fin w.length)
    (hlift : ∀ i, Y (σ i) ≤ 4 * (phaseHeight w i : ℤ)) : False := by
  have hmain := three_mul_lambda_lt w hd hi Y hK hK1 hE σ hlift
  obtain ⟨hpos, -⟩ := lambda_lt_of_floor w hd hi 1 one_pos (fun i => phaseHeight_pos w hd i)
  rw [hlen] at hmain hpos
  have hw : w ≠ [] := by rintro rfl; simp [cycleDenominator] at hd
  have hK1' : 1 ≤ K := hlen ▸ List.length_pos_iff.mpr hw
  have haR : (a : ℝ) = 5 * K - 2 := by
    have : (a : ℝ) + 2 = 5 * K := by exact_mod_cast ha
    linarith
  have hbR : (b : ℝ) = 3 * K - 2 := by
    have : (b : ℝ) + 2 = 3 * K := by exact_mod_cast hb
    linarith
  have ha0 : 0 < a := by omega
  have hb0 : 0 < b := by omega
  -- S ≥ s + 1
  have hS : s + 1 ≤ w.sum := by
    by_contra hcon
    have hle : w.sum ≤ s := by omega
    have h1 : (2 : ℝ) ^ w.sum < 3 ^ K := by
      have : 2 ^ w.sum < 3 ^ K := lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) hle) hs
      exact_mod_cast this
    have h2 := Real.log_lt_log (by positivity) h1
    rw [Real.log_pow, Real.log_pow] at h2
    linarith
  -- logs of the certificate
  have hcR : ((3 : ℝ) ^ (3 * K * K) * (a : ℝ) ^ 4) ≤ (2 : ℝ) ^ (3 * K * (s + 1)) * (b : ℝ) ^ 4 := by
    exact_mod_cast hc
  have hl := Real.log_le_log (by positivity) hcR
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow, haR, hbR] at hl
  push_cast at hl
  have hSR : (s : ℝ) + 1 ≤ w.sum := by exact_mod_cast hS
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK1'
  have : 3 * (K : ℝ) * ((s : ℝ) + 1) * Real.log 2 ≤ 3 * K * w.sum * Real.log 2 := by
    have := mul_le_mul_of_nonneg_left hSR (by positivity : (0 : ℝ) ≤ 3 * K * Real.log 2)
    nlinarith
  nlinarith

/-- K = 29 (S₀ = 46) is excluded. -/
theorem not_convex_29 (w : List ℕ) (hd : 0 < cycleDenominator w)
    (hi : (cycleRoot w).den = 1) (hlen : w.length = 29) (Y : ℕ → ℤ) (hK : Y w.length = 2 * Y 0)
    (hK1 : Y (w.length + 1) = 2 * Y 1)
    (hE : ∀ j < w.length, 1 ≤ Y (j + 2) - 2 * Y (j + 1) + Y j)
    (σ : Fin w.length ≃ Fin w.length)
    (hlift : ∀ i, Y (σ i) ≤ 4 * (phaseHeight w i : ℤ)) : False :=
  not_convex_of_cert 29 45 143 85 rfl rfl (by decide +kernel) (by decide +kernel)
    w hd hi hlen Y hK hK1 hE σ hlift

/-- K = 94 (S₀ = 149) is excluded. -/
theorem not_convex_94 (w : List ℕ) (hd : 0 < cycleDenominator w)
    (hi : (cycleRoot w).den = 1) (hlen : w.length = 94) (Y : ℕ → ℤ) (hK : Y w.length = 2 * Y 0)
    (hK1 : Y (w.length + 1) = 2 * Y 1)
    (hE : ∀ j < w.length, 1 ≤ Y (j + 2) - 2 * Y (j + 1) + Y j)
    (σ : Fin w.length ≃ Fin w.length)
    (hlift : ∀ i, Y (σ i) ≤ 4 * (phaseHeight w i : ℤ)) : False :=
  not_convex_of_cert 94 148 468 280 rfl rfl (by decide +kernel) (by decide +kernel)
    w hd hi hlen Y hK hK1 hE σ hlift

/-- K = 253 (S₀ = 401) is excluded. -/
theorem not_convex_253 (w : List ℕ) (hd : 0 < cycleDenominator w)
    (hi : (cycleRoot w).den = 1) (hlen : w.length = 253) (Y : ℕ → ℤ) (hK : Y w.length = 2 * Y 0)
    (hK1 : Y (w.length + 1) = 2 * Y 1)
    (hE : ∀ j < w.length, 1 ≤ Y (j + 2) - 2 * Y (j + 1) + Y j)
    (σ : Fin w.length ≃ Fin w.length)
    (hlift : ∀ i, Y (σ i) ≤ 4 * (phaseHeight w i : ℤ)) : False :=
  not_convex_of_cert 253 400 1263 757 rfl rfl (by decide +kernel) (by decide +kernel)
    w hd hi hlen Y hK hK1 hE σ hlift

end CollatzConjecture.ConvexThreeLevelLogWindow
