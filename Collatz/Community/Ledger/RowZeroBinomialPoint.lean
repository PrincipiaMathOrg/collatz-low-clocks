import Mathlib
import Collatz.Community.Ledger.RowZeroCycleRotation

/-!
# Binomial point lower bound near the mean for `p = log 2 / log 3`

Analytic input (B) of the row-zero concentration lower bound (lean-d419b5a4a42c, findings
n-11ee9e9240):

* `binomial_point`: for `p = log 2 / log 3`, `m ≥ 100 (h+10)^2` and `|k - m p| ≤ h + 10`,
  `C(m,k) p^k (1-p)^(m-k) ≥ 1 / (2 √m)`.
* `card_ones`: `#{w : Fin (n+1) → Bool | ones w = k} = C(n+1, k)`.

Proof of `binomial_point`: Mathlib's Stirling bounds `√π ≤ stirlingSeq n ≤ e/√2` give
`C(m,k) p^k q^j ≥ √π √(2m) / (e² √k √j) · (m p / k)^k (m q / j)^j` (`j = m - k`, `q = 1 - p`);
`log x ≤ x - 1` gives `(m p/k)^k (m q/j)^j ≥ exp (-(k - m p)^2 / (m p q)) ≥ 19/20`;
`√k √j ≤ m/2`; and `e² < 7.39 < 3.8 · √3 · 1.414`.
-/

namespace CollatzConjecture.RowZeroBinomialPoint
open Real

theorem p_bounds :
    (6309 / 10000 : ℝ) < Real.log 2 / Real.log 3 ∧ Real.log 2 / Real.log 3 < 631 / 1000 := by
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have a := Real.log_two_gt_d9
  have b := Real.log_two_lt_d9
  have c := Real.log_three_gt_d9
  have d := Real.log_three_lt_d9
  norm_num at a b c d
  constructor
  · rw [lt_div_iff₀ h3]; linarith
  · rw [div_lt_iff₀ h3]; linarith

theorem pq_bound (p : ℝ) (h1 : 6309 / 10000 < p) (h2 : p < 631 / 1000) :
    (2327 / 10000 : ℝ) ≤ p * (1 - p) := by
  nlinarith

theorem stirling_upper (n : ℕ) (hn : 0 < n) :
    (n.factorial : ℝ) ≤ Real.exp 1 * √(n : ℝ) * ((n : ℝ) / Real.exp 1) ^ n := by
  have h1 : Stirling.stirlingSeq n ≤ Real.exp 1 / √2 := by
    have := Stirling.stirlingSeq'_antitone (Nat.zero_le (n - 1))
    have e : n - 1 + 1 = n := by omega
    simp only [Function.comp_apply, Nat.succ_eq_add_one, e, zero_add,
      Stirling.stirlingSeq_one] at this
    exact this
  unfold Stirling.stirlingSeq at h1
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hpos : 0 < √(2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n := by positivity
  rw [div_le_iff₀ hpos, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)] at h1
  have h2 : (0 : ℝ) < √2 := by positivity
  calc (n.factorial : ℝ)
      ≤ Real.exp 1 / √2 * (√2 * √(n : ℝ) * ((n : ℝ) / Real.exp 1) ^ n) := h1
    _ = Real.exp 1 / √2 * √2 * (√(n : ℝ) * ((n : ℝ) / Real.exp 1) ^ n) := by ring
    _ = Real.exp 1 * (√(n : ℝ) * ((n : ℝ) / Real.exp 1) ^ n) := by
        rw [div_mul_cancel₀ _ (ne_of_gt h2)]
    _ = Real.exp 1 * √(n : ℝ) * ((n : ℝ) / Real.exp 1) ^ n := by ring

theorem stirling_lower (n : ℕ) (hn : n ≠ 0) :
    √π * √(2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n ≤ (n.factorial : ℝ) := by
  have h1 := Stirling.sqrt_pi_le_stirlingSeq hn
  unfold Stirling.stirlingSeq at h1
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hpos : 0 < √(2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n := by positivity
  rw [le_div_iff₀ hpos] at h1
  calc √π * √(2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n
      = √π * (√(2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n) := by ring
    _ ≤ (n.factorial : ℝ) := h1

theorem pow_ge_exp {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    Real.exp (n * (1 - b / a)) ≤ (a / b) ^ n := by
  have hab : 0 < a / b := div_pos ha hb
  rw [show (a / b) ^ n = Real.exp (Real.log ((a / b) ^ n)) from
    (Real.exp_log (pow_pos hab n)).symm, Real.log_pow]
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
  have h := Real.log_le_sub_one_of_pos (div_pos hb ha)
  have e : Real.log (a / b) = -Real.log (b / a) := by rw [← Real.log_inv, inv_div]
  linarith

set_option maxHeartbeats 4000000 in
/-- **Binomial point lower bound near the mean**, `p = log 2 / log 3`. -/
theorem binomial_point (h m k : ℕ) (hm : 100 * (h + 10) ^ 2 ≤ m)
    (hk : |(k : ℝ) - m * (Real.log 2 / Real.log 3)| ≤ h + 10) :
    1 / (2 * √(m : ℝ)) ≤
      (Nat.choose m k : ℝ) * (Real.log 2 / Real.log 3) ^ k *
        (1 - Real.log 2 / Real.log 3) ^ (m - k) := by
  obtain ⟨hp1, hp2⟩ := p_bounds
  set p := Real.log 2 / Real.log 3 with hpdef
  have hpq := pq_bound p hp1 hp2
  have hp0 : 0 < p := by linarith
  have hq : 0 < 1 - p := by linarith
  have hmR : 100 * ((h : ℝ) + 10) ^ 2 ≤ m := by exact_mod_cast hm
  have hh0 : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  have hm0 : (10000 : ℝ) ≤ m := by nlinarith
  have hhm : (h : ℝ) + 10 ≤ m / 1000 := by nlinarith
  have hab := abs_le.mp hk
  have hmp1 : 6309 / 10000 * (m : ℝ) ≤ m * p := by nlinarith
  have hmp2 : (m : ℝ) * p ≤ 631 / 1000 * m := by nlinarith
  have hkpos : (0 : ℝ) < k := by nlinarith
  have hklt : (k : ℝ) < m := by nlinarith
  have hk0 : 0 < k := by exact_mod_cast hkpos
  have hkm : k < m := by exact_mod_cast hklt
  obtain ⟨j, rfl⟩ : ∃ j, m = k + j := ⟨m - k, by omega⟩
  have hj0 : 0 < j := by omega
  rw [Nat.add_sub_cancel_left]
  push_cast at hmR hab hm0 hhm ⊢
  have hK : (0 : ℝ) < k := hkpos
  have hJ : (0 : ℝ) < j := by exact_mod_cast hj0
  have hsk : 0 < √(k : ℝ) := Real.sqrt_pos.mpr hK
  have hsj : 0 < √(j : ℝ) := Real.sqrt_pos.mpr hJ
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hM : (0 : ℝ) < (k : ℝ) + j := by linarith
  -- factorial identity and Stirling bounds
  have hchoose : (Nat.choose (k + j) k : ℝ) * (k.factorial : ℝ) * (j.factorial : ℝ) =
      ((k + j).factorial : ℝ) := by
    have := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right k j)
    rw [Nat.add_sub_cancel_left] at this
    exact_mod_cast this
  have hL := stirling_lower (k + j) (by omega)
  push_cast at hL
  have hUk := stirling_upper k hk0
  have hUj := stirling_upper j hj0
  have hUkpos : 0 < Real.exp 1 * √(k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k :=
    mul_pos (mul_pos he hsk) (pow_pos (div_pos hK he) k)
  have hUjpos : 0 < Real.exp 1 * √(j : ℝ) * ((j : ℝ) / Real.exp 1) ^ j :=
    mul_pos (mul_pos he hsj) (pow_pos (div_pos hJ he) j)
  -- the main product
  set B : ℝ := √π * √(2 * ((k : ℝ) + j)) / (Real.exp 1 * Real.exp 1 * √(k : ℝ) * √(j : ℝ))
    with hBdef
  set A : ℝ := (((k : ℝ) + j) * p / k) ^ k * (((k : ℝ) + j) * (1 - p) / j) ^ j with hAdef
  have hiden : B * A * ((Real.exp 1 * √(k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k) *
      (Real.exp 1 * √(j : ℝ) * ((j : ℝ) / Real.exp 1) ^ j)) =
      √π * √(2 * ((k : ℝ) + j)) * (((k : ℝ) + j) / Real.exp 1) ^ (k + j) * p ^ k *
        (1 - p) ^ j := by
    have h1 : √(k : ℝ) ≠ 0 := ne_of_gt hsk
    have h2 : √(j : ℝ) ≠ 0 := ne_of_gt hsj
    have h3 : (k : ℝ) ≠ 0 := ne_of_gt hK
    have h4 : (j : ℝ) ≠ 0 := ne_of_gt hJ
    have h5 : Real.exp 1 ≠ 0 := ne_of_gt he
    rw [hBdef, hAdef]
    all_goals simp only [div_pow, mul_pow, pow_add]
    all_goals field_simp
    all_goals ring
  have hcp : 0 ≤ (Nat.choose (k + j) k : ℝ) * p ^ k * (1 - p) ^ j :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0.le k)) (pow_nonneg hq.le j)
  have hX : B * A * ((Real.exp 1 * √(k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k) *
      (Real.exp 1 * √(j : ℝ) * ((j : ℝ) / Real.exp 1) ^ j)) ≤
      (Nat.choose (k + j) k : ℝ) * p ^ k * (1 - p) ^ j *
      ((Real.exp 1 * √(k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k) *
      (Real.exp 1 * √(j : ℝ) * ((j : ℝ) / Real.exp 1) ^ j)) := by
    rw [hiden]
    calc √π * √(2 * ((k : ℝ) + j)) * (((k : ℝ) + j) / Real.exp 1) ^ (k + j) * p ^ k *
          (1 - p) ^ j
        ≤ ((k + j).factorial : ℝ) * p ^ k * (1 - p) ^ j :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hL (pow_nonneg hp0.le k))
            (pow_nonneg hq.le j)
      _ = (Nat.choose (k + j) k : ℝ) * p ^ k * (1 - p) ^ j *
          ((k.factorial : ℝ) * (j.factorial : ℝ)) := by rw [← hchoose]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (mul_le_mul hUk hUj (by positivity) hUkpos.le) hcp
  have hBA : B * A ≤ (Nat.choose (k + j) k : ℝ) * p ^ k * (1 - p) ^ j :=
    le_of_mul_le_mul_right hX (mul_pos hUkpos hUjpos)
  -- the exponential factor
  have hA1 := pow_ge_exp (a := ((k : ℝ) + j) * p) (b := (k : ℝ)) (mul_pos hM hp0) hK k
  have hA2 := pow_ge_exp (a := ((k : ℝ) + j) * (1 - p)) (b := (j : ℝ)) (mul_pos hM hq) hJ j
  have hE : (k : ℝ) * (1 - k / (((k : ℝ) + j) * p)) + j * (1 - j / (((k : ℝ) + j) * (1 - p))) =
      -(((k : ℝ) - ((k : ℝ) + j) * p) ^ 2 / (((k : ℝ) + j) * p * (1 - p))) := by
    have h3 : ((k : ℝ) + j) * p ≠ 0 := ne_of_gt (mul_pos hM hp0)
    have h4 : ((k : ℝ) + j) * (1 - p) ≠ 0 := ne_of_gt (mul_pos hM hq)
    have h5 : ((k : ℝ) + j) * p * (1 - p) ≠ 0 := ne_of_gt (mul_pos (mul_pos hM hp0) hq)
    field_simp
    ring
  have hEb : -(1 / 20 : ℝ) ≤ -(((k : ℝ) - ((k : ℝ) + j) * p) ^ 2 / (((k : ℝ) + j) * p * (1 - p))) := by
    have hsq : ((k : ℝ) - ((k : ℝ) + j) * p) ^ 2 ≤ ((h : ℝ) + 10) ^ 2 := sq_le_sq' hab.1 hab.2
    have hden : 0 < ((k : ℝ) + j) * p * (1 - p) := mul_pos (mul_pos hM hp0) hq
    rw [neg_le_neg_iff, div_le_iff₀ hden]
    have hmpq : ((k : ℝ) + j) * (2327 / 10000) ≤ ((k : ℝ) + j) * (p * (1 - p)) :=
      mul_le_mul_of_nonneg_left hpq hM.le
    nlinarith
  have hAge : (19 / 20 : ℝ) ≤ A := by
    set E := (k : ℝ) * (1 - k / (((k : ℝ) + j) * p)) + j * (1 - j / (((k : ℝ) + j) * (1 - p)))
      with hEdef
    have hE1 : -(1 / 20 : ℝ) ≤ E := by rw [hE]; exact hEb
    calc (19 / 20 : ℝ) ≤ E + 1 := by linarith
      _ ≤ Real.exp E := Real.add_one_le_exp E
      _ = Real.exp ((k : ℝ) * (1 - k / (((k : ℝ) + j) * p))) *
          Real.exp ((j : ℝ) * (1 - j / (((k : ℝ) + j) * (1 - p)))) := by
          rw [hEdef, Real.exp_add]
      _ ≤ A := by
          rw [hAdef]
          exact mul_le_mul hA1 hA2 (Real.exp_pos _).le
            (pow_nonneg (div_pos (mul_pos hM hp0) hK).le k)
  have hB0 : 0 ≤ B := by
    rw [hBdef]; positivity
  -- the constant
  have hfinal : 1 / (2 * √((k : ℝ) + j)) ≤ B * (19 / 20) := by
    have hsm : √(2 * ((k : ℝ) + j)) = √2 * √((k : ℝ) + j) :=
      Real.sqrt_mul (by norm_num) _
    have hmm : √((k : ℝ) + j) * √((k : ℝ) + j) = (k : ℝ) + j := Real.mul_self_sqrt hM.le
    have hsM : 0 < √((k : ℝ) + j) := Real.sqrt_pos.mpr hM
    have hkk : √(k : ℝ) ^ 2 = k := Real.sq_sqrt hK.le
    have hjj : √(j : ℝ) ^ 2 = j := Real.sq_sqrt hJ.le
    have hkj : √(k : ℝ) * √(j : ℝ) ≤ ((k : ℝ) + j) / 2 := by
      nlinarith [sq_nonneg (√(k : ℝ) - √(j : ℝ))]
    have hexp := Real.exp_one_lt_d9
    norm_num at hexp
    have hee : Real.exp 1 * Real.exp 1 ≤ 739 / 100 := by nlinarith
    have hpi : (173 / 100 : ℝ) ≤ √π := by
      rw [Real.le_sqrt' (by norm_num)]
      nlinarith [Real.pi_gt_three]
    have hs2 : (1414 / 1000 : ℝ) ≤ √2 := by
      rw [Real.le_sqrt' (by norm_num)]
      norm_num
    have hden : 0 < Real.exp 1 * Real.exp 1 * √(k : ℝ) * √(j : ℝ) := by positivity
    rw [hBdef, show √π * √(2 * ((k : ℝ) + j)) / (Real.exp 1 * Real.exp 1 * √(k : ℝ) * √(j : ℝ)) *
        (19 / 20) = (19 / 20 * √π * √(2 * ((k : ℝ) + j))) /
          (Real.exp 1 * Real.exp 1 * √(k : ℝ) * √(j : ℝ)) by ring]
    rw [div_le_div_iff₀ (by positivity) hden]
    have h1 : Real.exp 1 * Real.exp 1 * √(k : ℝ) * √(j : ℝ) ≤ 739 / 100 * (((k : ℝ) + j) / 2) := by
      calc Real.exp 1 * Real.exp 1 * √(k : ℝ) * √(j : ℝ)
          = (Real.exp 1 * Real.exp 1) * (√(k : ℝ) * √(j : ℝ)) := by ring
        _ ≤ 739 / 100 * (((k : ℝ) + j) / 2) :=
          mul_le_mul hee hkj (by positivity) (by norm_num)
    have h2 : (173 / 100 : ℝ) * (1414 / 1000) ≤ √π * √2 :=
      mul_le_mul hpi hs2 (by norm_num) (by positivity)
    have h3 : 19 / 20 * √π * √(2 * ((k : ℝ) + j)) * (2 * √((k : ℝ) + j)) =
        19 / 10 * (√π * √2) * ((k : ℝ) + j) := by
      rw [hsm]
      calc 19 / 20 * √π * (√2 * √((k : ℝ) + j)) * (2 * √((k : ℝ) + j))
          = 19 / 10 * (√π * √2) * (√((k : ℝ) + j) * √((k : ℝ) + j)) := by ring
        _ = 19 / 10 * (√π * √2) * ((k : ℝ) + j) := by rw [hmm]
    rw [h3]
    have h4 : (173 / 100 : ℝ) * (1414 / 1000) * ((k : ℝ) + j) ≤ √π * √2 * ((k : ℝ) + j) :=
      mul_le_mul_of_nonneg_right h2 hM.le
    nlinarith
  calc 1 / (2 * √((k : ℝ) + j)) ≤ B * (19 / 20) := hfinal
    _ ≤ B * A := mul_le_mul_of_nonneg_left hAge hB0
    _ ≤ _ := hBA

/-- The number of Boolean words of length `n + 1` with `k` ones is `C(n+1, k)`. -/
theorem card_ones (n k : ℕ) :
    (Finset.univ.filter (fun w : Fin (n + 1) → Bool =>
      CollatzConjecture.RowZeroCycleRotation.ones w = k)).card = (n + 1).choose k := by
  have : (Finset.univ.filter (fun w : Fin (n + 1) → Bool =>
      CollatzConjecture.RowZeroCycleRotation.ones w = k)).card =
      (Finset.powersetCard k (Finset.univ : Finset (Fin (n + 1)))).card := by
    apply Finset.card_nbij' (fun w => Finset.univ.filter (fun i => w i = true))
      (fun s i => decide (i ∈ s))
    · intro w hw
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hw
      simp only [Finset.mem_coe, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      rw [← hw]
      rfl
    · intro s hs
      simp only [Finset.mem_coe, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hs
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
      unfold CollatzConjecture.RowZeroCycleRotation.ones
      rw [← hs]
      congr 1
      ext i
      simp
    · intro w _
      funext i
      simp
    · intro s _
      ext i
      simp
  rw [this, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

#print axioms binomial_point
#print axioms card_ones

end CollatzConjecture.RowZeroBinomialPoint
