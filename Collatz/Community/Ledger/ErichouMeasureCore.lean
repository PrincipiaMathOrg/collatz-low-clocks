import Mathlib

/-!
# Erichou measure E, assembly core (Proposition 7 and §9 of n-87bef27f4c; skeleton n-2a64b6c495)

For each odd `k` the construction `P = (x-8)^5 (x-9)^7 (x-10)^2 (x-12)^12`, `n = 13k`,
`F = P^k / x^(n+1)`, `I₁ = ∫₈⁹ F`, `I₂ = ∫₉¹² F` supplies (steps 1-6 of the skeleton; Lean parts
A-D) the data packaged in `Data k`:
* `M = lcm(1..13k)` with `0 < M ≤ 4^(13k-1)` (step 1);
* `Iᵢ = p θᵢ + Bᵢ` with `θ₁ = log(9/8)`, `θ₂ = log(4/3)`, `p = p_n ∈ ℤ` (step 2);
* `M B₁, M B₂ ∈ ℤ` (step 3);
* `I₁ < 0 < I₂`, `p < 0` (step 4);
* `-I₁ ≤ t^k/8`, `I₂ ≤ 3 t^k/8` with `t = 1/(3·4^13)` (step 5: `|F| ≤ t^k/x ≤ t^k/8`);
* `|p| 4^(13k) ≤ 3^(61k)` (step 6).

This file proves, from `∀ k odd, Data k`, Theorem 1:
`2/(3K)^61 ≤ S log 2 - K log 3` whenever `1 ≤ K` and `3^K < 2^S`
(`theorem1`), in the shape `(2/3^61)/K^61` consumed by `LevelPeakBound.one_sided_switch_count`
(`theorem1_rpow`), and in the board form `10^(-81)/K^61 ≤ S - K log₂ 3` (`erichou_T1_of_data`).
The data are hypotheses here; the final `ErichouMeasureMain` instantiates them from parts A-D.
-/

namespace CollatzConjecture.ErichouMeasureCore

open Real

noncomputable def θ₁ : ℝ := Real.log (9 / 8)
noncomputable def θ₂ : ℝ := Real.log (4 / 3)
noncomputable def tt : ℝ := 1 / (3 * 4 ^ 13)

/-- The outputs of steps 1-6 of n-2a64b6c495 at one odd `k`. -/
structure Data (k : ℕ) where
  M : ℕ
  p : ℤ
  B₁ : ℝ
  B₂ : ℝ
  I₁ : ℝ
  I₂ : ℝ
  M_pos : 0 < M
  M_le : (M : ℝ) ≤ 4 ^ (13 * k - 1)
  hI₁ : I₁ = p * θ₁ + B₁
  hI₂ : I₂ = p * θ₂ + B₂
  int₁ : ∃ z : ℤ, (M : ℝ) * B₁ = z
  int₂ : ∃ z : ℤ, (M : ℝ) * B₂ = z
  I₁_neg : I₁ < 0
  I₂_pos : 0 < I₂
  I₁_le : -I₁ ≤ tt ^ k / 8
  I₂_le : I₂ ≤ 3 * tt ^ k / 8
  p_neg : p < 0
  p_le : |(p : ℝ)| * 4 ^ (13 * k) ≤ 3 ^ (61 * k)

/-- `a θ₂ - b θ₁ = S log 2 - K log 3` for `a = 2S - 3K`, `b = 2K - S`. -/
theorem form_eq (S K : ℕ) :
    ((2 * S - 3 * K : ℤ) : ℝ) * θ₂ - ((2 * K - S : ℤ) : ℝ) * θ₁
      = S * Real.log 2 - K * Real.log 3 := by
  have h98 : Real.log (9 / 8) = 2 * Real.log 3 - 3 * Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num)]
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, show (8 : ℝ) = 2 ^ 3 by norm_num,
      Real.log_pow, Real.log_pow]
    push_cast; ring
  have h43 : Real.log (4 / 3) = 2 * Real.log 2 - Real.log 3 := by
    rw [Real.log_div (by norm_num) (by norm_num)]
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast; ring
  simp only [θ₁, θ₂, h98, h43]
  push_cast; ring

/-- Proposition 7 at one odd `k`, with the §9 size bound. -/
theorem prop7 {k K S : ℕ} (D : Data k) (hK : K ≤ 16 * 3 ^ (k - 1)) (hk : 1 ≤ k)
    (hpos : 0 < S * Real.log 2 - K * Real.log 3)
    (ha : 1 ≤ 2 * (S : ℤ) - 3 * K) (hb : 0 ≤ 2 * (K : ℤ) - S) (hab : 5 * S ≤ 10 * K) :
    2 / (3 : ℝ) ^ (61 * k) ≤ S * Real.log 2 - K * Real.log 3 := by
  set Λ := S * Real.log 2 - K * Real.log 3 with hΛ
  set a : ℤ := 2 * S - 3 * K
  set b : ℤ := 2 * K - S
  obtain ⟨z₁, hz₁⟩ := D.int₁
  obtain ⟨z₂, hz₂⟩ := D.int₂
  have hM : (0 : ℝ) < D.M := by exact_mod_cast D.M_pos
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hb' : (0 : ℝ) ≤ b := by exact_mod_cast hb
  -- E and J
  set E : ℝ := D.M * (a * D.I₂ - b * D.I₁)
  set J : ℤ := a * z₂ - b * z₁
  have hΛ' : Λ = (a : ℝ) * θ₂ - (b : ℝ) * θ₁ := (form_eq S K).symm
  have hEJ : E = D.M * D.p * Λ + J := by
    simp only [E, J, D.hI₁, D.hI₂]
    push_cast
    rw [← hz₁, ← hz₂, hΛ']
    ring
  have hE0 : 0 < E := by
    have : 0 < (a : ℝ) * D.I₂ - b * D.I₁ := by
      have h1 : 0 < (a : ℝ) * D.I₂ := mul_pos (by linarith) D.I₂_pos
      have h2 : (b : ℝ) * D.I₁ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb' D.I₁_neg.le
      linarith
    exact mul_pos hM this
  -- size: E ≤ 1/2
  have ht : 0 < tt := by norm_num [tt]
  have htk : 0 < tt ^ k := pow_pos ht k
  have hsum : (a : ℝ) * D.I₂ - b * D.I₁ ≤ (3 * a + b) * tt ^ k / 8 := by
    have h1 : (a : ℝ) * D.I₂ ≤ a * (3 * tt ^ k / 8) :=
      mul_le_mul_of_nonneg_left D.I₂_le (by linarith)
    have h2 : (b : ℝ) * (-D.I₁) ≤ b * (tt ^ k / 8) := mul_le_mul_of_nonneg_left D.I₁_le hb'
    nlinarith
  have h3ab : (3 * a + b : ℝ) ≤ 3 * K := by
    have : 3 * a + b ≤ 3 * (K : ℤ) := by simp only [a, b]; omega
    exact_mod_cast this
  have hpow : (4 : ℝ) ^ (13 * k - 1) * tt ^ k = 1 / (4 * 3 ^ k) := by
    have e : 13 * k = (13 * k - 1) + 1 := by omega
    have h4 : (4 : ℝ) ^ (13 * k) = 4 ^ (13 * k - 1) * 4 := by rw [e, pow_succ]; simp
    have : (4 : ℝ) ^ (13 * k) * tt ^ k = 1 / 3 ^ k := by
      rw [tt, div_pow, one_pow, mul_pow, pow_mul]; field_simp
    have h4pos : (0 : ℝ) < 4 ^ (13 * k - 1) := by positivity
    rw [h4] at this
    field_simp
    field_simp at this
    nlinarith
  have hE : E ≤ 1 / 2 := by
    have hfac : (0 : ℝ) ≤ 3 * a + b := by linarith
    calc E ≤ D.M * ((3 * a + b) * tt ^ k / 8) := mul_le_mul_of_nonneg_left hsum hM.le
      _ ≤ 4 ^ (13 * k - 1) * ((3 * K) * tt ^ k / 8) := by
          apply mul_le_mul D.M_le _ (by positivity) (by positivity)
          gcongr
      _ = 3 * K / 8 * (4 ^ (13 * k - 1) * tt ^ k) := by ring
      _ = 3 * K / (32 * 3 ^ k) := by rw [hpow]; field_simp; ring
      _ ≤ 1 / 2 := by
          have h3k : (3 : ℝ) ^ k = 3 * 3 ^ (k - 1) := by
            rw [← pow_succ']; congr 1; omega
          have hK' : (K : ℝ) ≤ 16 * 3 ^ (k - 1) := by exact_mod_cast hK
          rw [div_le_iff₀ (by positivity), h3k]
          nlinarith
  -- J ≥ 1
  have hp : (D.p : ℝ) < 0 := by exact_mod_cast D.p_neg
  have hJpos : (0 : ℝ) < J := by
    have : (J : ℝ) = E - D.M * D.p * Λ := by rw [hEJ]; ring
    rw [this]
    have : D.M * D.p * Λ < 0 := by
      have := mul_neg_of_pos_of_neg hM hp
      exact mul_neg_of_neg_of_pos this hpos
    linarith
  have hJ1 : (1 : ℝ) ≤ J := by
    have : (0 : ℤ) < J := by exact_mod_cast hJpos
    exact_mod_cast this
  -- M |p| Λ ≥ 1/2
  have habs : |(D.p : ℝ)| = -D.p := abs_of_neg hp
  have hkey : 1 / 2 ≤ D.M * |(D.p : ℝ)| * Λ := by
    rw [habs]
    have : (J : ℝ) = E - D.M * D.p * Λ := by rw [hEJ]; ring
    nlinarith
  -- 4 M |p| ≤ 3^(61k)
  have hMp : 4 * ((D.M : ℝ) * |(D.p : ℝ)|) ≤ 3 ^ (61 * k) := by
    have e : 13 * k = (13 * k - 1) + 1 := by omega
    have h4 : (4 : ℝ) ^ (13 * k) = 4 ^ (13 * k - 1) * 4 := by rw [e, pow_succ]; simp
    have hp0 : 0 ≤ |(D.p : ℝ)| := abs_nonneg _
    have hB : 4 * ((4 : ℝ) ^ (13 * k - 1) * |(D.p : ℝ)|) ≤ 3 ^ (61 * k) := by
      calc 4 * ((4 : ℝ) ^ (13 * k - 1) * |(D.p : ℝ)|)
          = |(D.p : ℝ)| * (4 ^ (13 * k - 1) * 4) := by ring
        _ = |(D.p : ℝ)| * 4 ^ (13 * k) := by rw [h4]
        _ ≤ 3 ^ (61 * k) := D.p_le
    have hA : (D.M : ℝ) * |(D.p : ℝ)| ≤ 4 ^ (13 * k - 1) * |(D.p : ℝ)| :=
      mul_le_mul_of_nonneg_right D.M_le hp0
    linarith
  have h3pos : (0 : ℝ) < 3 ^ (61 * k) := by positivity
  rw [div_le_iff₀ h3pos]
  calc (2 : ℝ) ≤ 4 * ((D.M : ℝ) * |(D.p : ℝ)| * Λ) := by linarith
    _ = (4 * ((D.M : ℝ) * |(D.p : ℝ)|)) * Λ := by ring
    _ ≤ 3 ^ (61 * k) * Λ := mul_le_mul_of_nonneg_right hMp hpos.le
    _ = Λ * 3 ^ (61 * k) := by ring

/-- **Theorem 1** from the data: `2/(3K)^61 ≤ S log 2 - K log 3` when `1 ≤ K`, `3^K < 2^S`. -/
theorem theorem1 (hD : ∀ k, Odd k → Nonempty (Data k)) {K S : ℕ} (hK : 1 ≤ K)
    (h : 3 ^ K < 2 ^ S) :
    2 / ((3 : ℝ) * K) ^ 61 ≤ S * Real.log 2 - K * Real.log 3 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpos : 0 < S * Real.log 2 - K * Real.log 3 := by
    have h' : ((3 : ℝ) ^ K) < 2 ^ S := by exact_mod_cast h
    have := Real.log_lt_log (by positivity) h'
    rw [Real.log_pow, Real.log_pow] at this
    linarith
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  have hbig : (8 : ℝ) ≤ (3 * K) ^ 61 := by
    have : (1 : ℝ) ≤ K := by exact_mod_cast hK
    calc (8 : ℝ) ≤ 3 ^ 61 := by norm_num
      _ ≤ (3 * K) ^ 61 := by gcongr; linarith
  -- 3K < 2S
  have h32 : 3 * K < 2 * S := by
    have h9 : 9 ^ K < 4 ^ S := by
      have := Nat.pow_lt_pow_left h (show (2 : ℕ) ≠ 0 by norm_num)
      calc 9 ^ K = (3 ^ K) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
        _ < (2 ^ S) ^ 2 := this
        _ = 4 ^ S := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have h8 : 8 ^ K < 4 ^ S := lt_of_le_of_lt (Nat.pow_le_pow_left (by norm_num) K) h9
    have : 2 ^ (3 * K) < 2 ^ (2 * S) := by
      rw [pow_mul, pow_mul]; norm_num; exact h8
    exact (Nat.pow_lt_pow_iff_right (by norm_num)).mp this
  by_cases hS : 2 * K < S
  · -- easy case: Λ ≥ K log(4/3) + log 2 > K/4
    have hlog43 : (1 : ℝ) / 4 ≤ Real.log (4 / 3) := by
      have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 4 / 3)
      norm_num at this ⊢; linarith
    have hform := form_eq S K
    have hS' : (2 * K + 1 : ℝ) ≤ S := by exact_mod_cast hS
    have hΛ : (K : ℝ) / 4 ≤ S * Real.log 2 - K * Real.log 3 := by
      have h43 : Real.log (4 / 3) = 2 * Real.log 2 - Real.log 3 := by
        rw [Real.log_div (by norm_num) (by norm_num),
          show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
      have hK0 : (0 : ℝ) ≤ K := by positivity
      have h1 : (2 * K + 1 : ℝ) * Real.log 2 ≤ S * Real.log 2 :=
        mul_le_mul_of_nonneg_right hS' hl2.le
      have h2 : (K : ℝ) * (1 / 4) ≤ K * Real.log (4 / 3) :=
        mul_le_mul_of_nonneg_left hlog43 hK0
      rw [h43] at h2
      linarith
    have : 2 / ((3 : ℝ) * K) ^ 61 ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hK4 : (1 : ℝ) / 4 ≤ K / 4 := by
      have : (1 : ℝ) ≤ K := by exact_mod_cast hK
      linarith
    linarith
  · push Not at hS
    -- choose the least odd k with K ≤ 16 · 3^(k-1)
    have hex : ∃ k, Odd k ∧ K ≤ 16 * 3 ^ (k - 1) :=
      ⟨2 * K + 1, ⟨K, rfl⟩, by
        have : K < 3 ^ (2 * K) := Nat.lt_pow_self (by norm_num) |>.trans_le
          (Nat.pow_le_pow_right (by norm_num) (by omega))
        simp only [Nat.add_sub_cancel]; omega⟩
    classical
    let k := Nat.find hex
    have hk : Odd k ∧ K ≤ 16 * 3 ^ (k - 1) := Nat.find_spec hex
    have hk1 : 1 ≤ k := by obtain ⟨j, hj⟩ := hk.1; omega
    have h3k : 3 ^ k ≤ 3 * K := by
      by_cases h1 : k = 1
      · rw [h1]; omega
      · have hk3 : 3 ≤ k := by obtain ⟨j, hj⟩ := hk.1; omega
        have hmin := Nat.find_min hex (show k - 2 < k by omega)
        have hodd : Odd (k - 2) := by
          obtain ⟨j, hj⟩ := hk.1; exact ⟨j - 1, by omega⟩
        have hlt : 16 * 3 ^ (k - 2 - 1) < K := by
          by_contra hc; push Not at hc; exact hmin ⟨hodd, hc⟩
        have e : 3 ^ k = 27 * 3 ^ (k - 2 - 1) := by
          have hk' : k = (k - 2 - 1) + 3 := by omega
          conv_lhs => rw [hk']
          rw [pow_add]; ring
        omega
    obtain ⟨D⟩ := hD k hk.1
    have hmain := prop7 (S := S) D hk.2 hk1 hpos (by omega) (by omega) (by omega)
    have : 2 / ((3 : ℝ) * K) ^ 61 ≤ 2 / (3 : ℝ) ^ (61 * k) := by
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      rw [pow_mul']
      have : ((3 : ℝ) ^ k) ≤ 3 * K := by exact_mod_cast h3k
      gcongr
    linarith

/-- The shape `(2/3^61) / K^61` (rpow) consumed by `LevelPeakBound.one_sided_switch_count`. -/
theorem theorem1_rpow (hD : ∀ k, Odd k → Nonempty (Data k)) {K S : ℕ} (hK : 1 ≤ K)
    (h : (3 : ℝ) ^ K < 2 ^ S) :
    (2 / 3 ^ 61) / (K : ℝ) ^ (61 : ℝ) ≤ S * Real.log 2 - K * Real.log 3 := by
  have h' : 3 ^ K < 2 ^ S := by exact_mod_cast h
  have := theorem1 hD hK h'
  rw [show ((61 : ℝ)) = ((61 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [mul_pow] at this
  convert this using 1
  field_simp

/-- Board form: `10^(-81) / K^61 ≤ S - K log₂ 3`. -/
theorem erichou_T1_of_data (hD : ∀ k, Odd k → Nonempty (Data k)) (K S : ℕ) (hK : 1 ≤ K)
    (h : (3 : ℝ) ^ K < 2 ^ S) :
    (10 : ℝ) ^ (-81 : ℤ) / (K : ℝ) ^ (61 : ℝ) ≤ (S : ℝ) - K * Real.logb 2 3 := by
  have hr := theorem1_rpow hD hK h
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl21 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  have hKr : 0 < (K : ℝ) ^ (61 : ℝ) := by
    have : (0 : ℝ) < K := by exact_mod_cast hK
    positivity
  have heq : (S : ℝ) - K * Real.logb 2 3 = (S * Real.log 2 - K * Real.log 3) / Real.log 2 := by
    rw [Real.logb]; field_simp
  rw [heq, le_div_iff₀ hl2]
  have hc : (10 : ℝ) ^ (-81 : ℤ) ≤ 2 / 3 ^ 61 := by norm_num
  calc (10 : ℝ) ^ (-81 : ℤ) / (K : ℝ) ^ (61 : ℝ) * Real.log 2
      ≤ (10 : ℝ) ^ (-81 : ℤ) / (K : ℝ) ^ (61 : ℝ) * 1 := by
        apply mul_le_mul_of_nonneg_left hl21.le; positivity
    _ ≤ (2 / 3 ^ 61) / (K : ℝ) ^ (61 : ℝ) := by
        rw [mul_one]; exact div_le_div_of_nonneg_right hc hKr.le
    _ ≤ _ := hr

end CollatzConjecture.ErichouMeasureCore
