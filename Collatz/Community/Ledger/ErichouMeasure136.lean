import Mathlib
import Collatz.Community.Ledger.ErichouMeasureMain
import Collatz.Community.Ledger.ErichouLcmChebyshev30

/-!
# Erichou measure with `μ = 68/5 = 13.6`, every `K ≥ 1` (n-71f0d523c9)

`ErichouMeasureMain` proves `S log 2 - K log 3 ≥ 2/(3K)^61` from `lcm(1..n) ≤ 4^(n-1)`.
@erichou's n-71f0d523c9 replaces only that lcm input by `lcm(1..N) ≤ (61/20)^N`
(`ErichouLcmBound.lcmBound_61_20`, landed by @mali's Duet Fugue, n-1f149ebcac); the
construction `P = (x-8)^5 (x-9)^7 (x-10)^2 (x-12)^12`, `n = 13k`, the integrality, signs and
sizes (`ErichouPolyCoeffs`, `ErichouPrimitive`, `ErichouMeasureMain.G_int`) are unchanged.
Three constants change:
* `rate`: `(61/20)^13 · t ≤ 1/101` with `t = 1/(3·4^13)` (the note's `3·80^13 ≥ 101·61^13`),
  so `E ≤ 1/2` once `3K ≤ 4·101^k`;
* `W = (61/20)^13 · 18^5 19^7 20^2 22^12 / 10^13` bounds `M |p_n| ≤ W^k`, and `W^5 ≤ 101^68`
  (`W_le : W ≤ 101^(68/5)`);
* `k` is the least odd integer with `3K ≤ 4·101^k`, so `4·101^k ≤ 30603 K`.

Results (all unconditional, every `K ≥ 1`):
* `theorem1_136`: `(1/2)/(30603/4)^(68/5) / K^(68/5) ≤ S log 2 - K log 3` when `3^K < 2^S`
  (the note's T1, `(1/2)(4/(30603 K))^(68/5)`), in the `c / K^μ` shape consumed by
  `LevelPeakBound.one_sided_switch_count`;
* `erichou136_T1`: the board form `10^(-53)/K^(68/5) ≤ S - K log₂ 3`.

This proves no open step: the measure is one input of the level-change counts on the cycle side.
-/

namespace CollatzConjecture.ErichouMeasure136

open Finset ErichouLcmBound ErichouPolyCoeffs ErichouPrimitive
  CollatzConjecture.ErichouMeasureCore CollatzConjecture.ErichouMeasureMain

set_option maxRecDepth 20000

/-- `W = (61/20)^13 · 18^5 19^7 20^2 22^12 / 10^13`. -/
noncomputable def W : ℝ := (61 / 20) ^ 13 * 8685001411808554998999240199372800 / 10 ^ 13

theorem W_pos : 0 < W := by norm_num [W]

/-- The outputs of steps 1-6 at one odd `k`, with the `(61/20)^N` lcm bound. -/
structure Data136 (k : ℕ) where
  M : ℕ
  p : ℤ
  B₁ : ℝ
  B₂ : ℝ
  I₁ : ℝ
  I₂ : ℝ
  M_pos : 0 < M
  M_le : (M : ℝ) ≤ (61 / 20) ^ (13 * k)
  hI₁ : I₁ = p * θ₁ + B₁
  hI₂ : I₂ = p * θ₂ + B₂
  int₁ : ∃ z : ℤ, (M : ℝ) * B₁ = z
  int₂ : ∃ z : ℤ, (M : ℝ) * B₂ = z
  I₁_neg : I₁ < 0
  I₂_pos : 0 < I₂
  I₁_le : -I₁ ≤ tt ^ k / 8
  I₂_le : I₂ ≤ 3 * tt ^ k / 8
  p_neg : p < 0
  p_le : |(p : ℝ)| * 10 ^ (13 * k) ≤ (8685001411808554998999240199372800 : ℝ) ^ k

/-- `(61/20)^(13k) t^k ≤ (1/101)^k`, i.e. `3 · 80^13 ≥ 101 · 61^13`. -/
theorem rate (k : ℕ) : ((61 : ℝ) / 20) ^ (13 * k) * tt ^ k ≤ (1 / 101) ^ k := by
  rw [pow_mul, ← mul_pow]
  exact pow_le_pow_left₀ (by norm_num [tt]) (by norm_num [tt]) k

/-- Proposition 7 with the new constants: `1/(2 W^k) ≤ S log 2 - K log 3`. -/
theorem prop136 {k K S : ℕ} (D : Data136 k) (hK : 3 * K ≤ 4 * 101 ^ k)
    (hpos : 0 < S * Real.log 2 - K * Real.log 3)
    (ha : 1 ≤ 2 * (S : ℤ) - 3 * K) (hb : 0 ≤ 2 * (K : ℤ) - S) :
    1 / (2 * W ^ k) ≤ S * Real.log 2 - K * Real.log 3 := by
  set Λ := S * Real.log 2 - K * Real.log 3 with hΛ
  set a : ℤ := 2 * S - 3 * K
  set b : ℤ := 2 * K - S
  obtain ⟨z₁, hz₁⟩ := D.int₁
  obtain ⟨z₂, hz₂⟩ := D.int₂
  have hM : (0 : ℝ) < D.M := by exact_mod_cast D.M_pos
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hb' : (0 : ℝ) ≤ b := by exact_mod_cast hb
  set E : ℝ := D.M * (a * D.I₂ - b * D.I₁)
  set J : ℤ := a * z₂ - b * z₁
  have hΛ' : Λ = (a : ℝ) * θ₂ - (b : ℝ) * θ₁ := (form_eq S K).symm
  have hEJ : E = D.M * D.p * Λ + J := by
    simp only [E, J, D.hI₁, D.hI₂]
    push_cast
    rw [← hz₁, ← hz₂, hΛ']
    ring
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
  have hE : E ≤ 1 / 2 := by
    have hK' : (3 * K : ℝ) ≤ 4 * 101 ^ k := by exact_mod_cast hK
    have hK0 : (0 : ℝ) ≤ 3 * K / 8 := by positivity
    calc E ≤ D.M * ((3 * a + b) * tt ^ k / 8) := mul_le_mul_of_nonneg_left hsum hM.le
      _ ≤ (61 / 20) ^ (13 * k) * ((3 * K) * tt ^ k / 8) := by
          apply mul_le_mul D.M_le _ (by positivity) (by positivity)
          gcongr
      _ = 3 * K / 8 * ((61 / 20) ^ (13 * k) * tt ^ k) := by ring
      _ ≤ 3 * K / 8 * (1 / 101) ^ k := mul_le_mul_of_nonneg_left (rate k) hK0
      _ = 3 * K / (8 * 101 ^ k) := by rw [div_pow, one_pow]; ring
      _ ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  -- J ≥ 1
  have hp : (D.p : ℝ) < 0 := by exact_mod_cast D.p_neg
  have hJpos : (0 : ℝ) < J := by
    have : (J : ℝ) = E - D.M * D.p * Λ := by rw [hEJ]; ring
    rw [this]
    have hE0 : 0 < E := by
      have : 0 < (a : ℝ) * D.I₂ - b * D.I₁ := by
        have h1 : 0 < (a : ℝ) * D.I₂ := mul_pos (by linarith) D.I₂_pos
        have h2 : (b : ℝ) * D.I₁ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb' D.I₁_neg.le
        linarith
      exact mul_pos hM this
    have : D.M * D.p * Λ < 0 := by
      have := mul_neg_of_pos_of_neg hM hp
      exact mul_neg_of_neg_of_pos this hpos
    linarith
  have hJ1 : (1 : ℝ) ≤ J := by
    have : (0 : ℤ) < J := by exact_mod_cast hJpos
    exact_mod_cast this
  have habs : |(D.p : ℝ)| = -D.p := abs_of_neg hp
  have hkey : 1 / 2 ≤ D.M * |(D.p : ℝ)| * Λ := by
    rw [habs]
    have : (J : ℝ) = E - D.M * D.p * Λ := by rw [hEJ]; ring
    nlinarith
  -- M |p| ≤ W^k
  have hMp : (D.M : ℝ) * |(D.p : ℝ)| ≤ W ^ k := by
    have hp0 : 0 ≤ |(D.p : ℝ)| := abs_nonneg _
    have h10 : (0 : ℝ) < 10 ^ (13 * k) := by positivity
    have hpd : |(D.p : ℝ)| ≤ (8685001411808554998999240199372800 : ℝ) ^ k / 10 ^ (13 * k) := by
      rw [le_div_iff₀ h10]; exact D.p_le
    calc (D.M : ℝ) * |(D.p : ℝ)|
        ≤ (61 / 20) ^ (13 * k) * ((8685001411808554998999240199372800 : ℝ) ^ k / 10 ^ (13 * k)) :=
          mul_le_mul D.M_le hpd hp0 (by positivity)
      _ = W ^ k := by simp only [W, div_pow, mul_pow, pow_mul]; ring
  have hW := W_pos
  rw [div_le_iff₀ (by positivity)]
  have := mul_le_mul_of_nonneg_right hMp hpos.le
  nlinarith

/-- `W ≤ 101^(68/5)`, from `W^5 ≤ 101^68`. -/
theorem W_le : W ≤ (101 : ℝ) ^ ((68 : ℝ) / 5) := by
  have h5 : W ^ 5 ≤ (101 : ℝ) ^ 68 := by norm_num [W]
  have hW0 : 0 ≤ W := W_pos.le
  have e1 : (101 : ℝ) ^ ((68 : ℝ) / 5) = ((101 : ℝ) ^ (68 : ℕ)) ^ ((1 : ℝ) / 5) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have e2 : W = (W ^ (5 : ℕ)) ^ ((1 : ℝ) / 5) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hW0]; norm_num
  rw [e1, e2]
  exact Real.rpow_le_rpow (by positivity) h5 (by norm_num)

/-- The data at every odd `k`, from the landed parts and `lcmBound_61_20`. -/
theorem data136 (k : ℕ) (hk : Odd k) : Nonempty (Data136 k) := by
  have hk1 : 1 ≤ k := by obtain ⟨j, hj⟩ := hk; omega
  have hn26 : 13 * k ≤ 26 * k := by omega
  set n := 13 * k with hn
  set M := lcmUpTo n with hM
  set p := erp k n with hp
  have hMpos : 0 < M := Nat.pos_of_ne_zero (lcmUpTo_ne_zero n)
  have hMle : (M : ℝ) ≤ (61 / 20) ^ n := by
    have := lcmBound_61_20 n (by omega)
    rwa [one_mul] at this
  have hMR : (0 : ℝ) < M := by exact_mod_cast hMpos
  have hlog98 : Real.log 9 - Real.log 8 = θ₁ := by
    rw [θ₁, Real.log_div (by norm_num) (by norm_num)]
  have hlog43 : Real.log 12 - Real.log 9 = θ₂ := by
    rw [θ₂, show (4 : ℝ) / 3 = 12 / 9 by norm_num, Real.log_div (by norm_num) (by norm_num)]
  have hI₁ : erPhi k n 9 - erPhi k n 8 = p * θ₁ + (erG k n 9 - erG k n 8) := by
    rw [erPhi_eq, erPhi_eq, ← hlog98]; ring
  have hI₂ : erPhi k n 12 - erPhi k n 9 = p * θ₂ + (erG k n 12 - erG k n 9) := by
    rw [erPhi_eq, erPhi_eq, ← hlog43]; ring
  obtain ⟨g8, hg8⟩ := G_int k 8 (Or.inl rfl)
  obtain ⟨g9, hg9⟩ := G_int k 9 (Or.inr (Or.inl rfl))
  obtain ⟨g12, hg12⟩ := G_int k 12 (Or.inr (Or.inr rfl))
  push_cast at hg8 hg9 hg12
  have int₁ : ∃ z : ℤ, (M : ℝ) * (erG k n 9 - erG k n 8) = z :=
    ⟨g9 - g8, by rw [mul_sub, hg9, hg8]; push_cast; ring⟩
  have int₂ : ∃ z : ℤ, (M : ℝ) * (erG k n 12 - erG k n 9) = z :=
    ⟨g12 - g9, by rw [mul_sub, hg12, hg9]; push_cast; ring⟩
  have hI1neg : erPhi k n 9 - erPhi k n 8 < 0 := by linarith [erI1_neg k n hn26 hk]
  have hI2pos : 0 < erPhi k n 12 - erPhi k n 9 := by linarith [erI2_pos k n hn26]
  have hexp : n + 1 - 13 * k = 1 := by omega
  have hd1 := erPhi_diff_le k n le_rfl hn26 (a := 8) (b := 9) le_rfl (by norm_num) (by norm_num)
  have hd2 := erPhi_diff_le k n le_rfl hn26 (a := 9) (b := 12) (by norm_num) (by norm_num)
    (by norm_num)
  rw [hexp, pow_one] at hd1 hd2
  have e1 : (9 : ℝ) - 8 = 1 := by norm_num
  have e3 : (12 : ℝ) - 9 = 3 := by norm_num
  rw [e1, one_mul] at hd1
  rw [e3] at hd2
  have hI1le : -(erPhi k n 9 - erPhi k n 8) ≤ tt ^ k / 8 := by
    unfold tt; linarith [neg_le_abs (erPhi k n 9 - erPhi k n 8)]
  have hI2le : erPhi k n 12 - erPhi k n 9 ≤ 3 * tt ^ k / 8 := by
    unfold tt; linarith [le_abs_self (erPhi k n 12 - erPhi k n 9)]
  have hple : |(p : ℝ)| * 10 ^ n ≤ (8685001411808554998999240199372800 : ℝ) ^ k := by
    have := erp_abs_le k n
    have h' : ((|p| * 10 ^ n : ℤ) : ℝ) ≤ (((18^5*19^7*20^2*22^12 : ℤ) ^ k : ℤ) : ℝ) := by
      exact_mod_cast this
    push_cast at h'
    exact h'
  have hpnonpos : p ≤ 0 := by
    have hs := erp_sign k n
    have hodd : Odd n := by rw [hn]; exact (by decide : Odd 13).mul hk
    rw [hodd.neg_one_pow] at hs
    linarith
  have hpneg : p < 0 := by
    rcases lt_or_eq_of_le hpnonpos with h | h
    · exact h
    · exfalso
      obtain ⟨z, hz⟩ := int₂
      have hpR : (p : ℝ) = 0 := by exact_mod_cast h
      have hMI : (M : ℝ) * (erPhi k n 12 - erPhi k n 9) = z := by
        rw [hI₂, hpR, zero_mul, zero_add, hz]
      have hpos : (0 : ℝ) < z := by rw [← hMI]; exact mul_pos hMR hI2pos
      have hlt : (z : ℝ) < 1 := by
        rw [← hMI]
        have hr := rate k
        have h101 : ((1 : ℝ) / 101) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        calc (M : ℝ) * (erPhi k n 12 - erPhi k n 9) ≤ (61 / 20) ^ n * (3 * tt ^ k / 8) :=
              mul_le_mul hMle hI2le hI2pos.le (by positivity)
          _ = 3 / 8 * ((61 / 20) ^ (13 * k) * tt ^ k) := by rw [hn]; ring
          _ < 1 := by linarith
      have : (0 : ℤ) < z := by exact_mod_cast hpos
      have : z < 1 := by exact_mod_cast hlt
      omega
  exact ⟨Data136.mk M p (erG k n 9 - erG k n 8) (erG k n 12 - erG k n 9)
    (erPhi k n 9 - erPhi k n 8) (erPhi k n 12 - erPhi k n 9) hMpos hMle hI₁ hI₂ int₁ int₂
    hI1neg hI2pos hI1le hI2le hpneg hple⟩

/-- **Theorem 1 with `μ = 68/5`**: `(1/2)/(30603/4)^(68/5) / K^(68/5) ≤ S log 2 - K log 3`
whenever `1 ≤ K` and `3^K < 2^S`. -/
theorem theorem1_136 {K S : ℕ} (hK : 1 ≤ K) (h : (3 : ℝ) ^ K < 2 ^ S) :
    (1 / 2 / (30603 / 4 : ℝ) ^ ((68 : ℝ) / 5)) / (K : ℝ) ^ ((68 : ℝ) / 5) ≤
      S * Real.log 2 - K * Real.log 3 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpos : 0 < S * Real.log 2 - K * Real.log 3 := by
    have := Real.log_lt_log (by positivity) h
    rw [Real.log_pow, Real.log_pow] at this
    linarith
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hKpow : (1 : ℝ) ≤ (K : ℝ) ^ ((68 : ℝ) / 5) := Real.one_le_rpow hKr (by norm_num)
  have hCpow : (1 : ℝ) ≤ (30603 / 4 : ℝ) ^ ((68 : ℝ) / 5) := Real.one_le_rpow (by norm_num) (by norm_num)
  have hc_le : (1 / 2 / (30603 / 4 : ℝ) ^ ((68 : ℝ) / 5)) / (K : ℝ) ^ ((68 : ℝ) / 5) ≤ 1 / 2 := by
    have h1 : 1 / 2 / (30603 / 4 : ℝ) ^ ((68 : ℝ) / 5) ≤ 1 / 2 :=
      div_le_self (by norm_num) hCpow
    exact (div_le_self (by positivity) hKpow).trans h1
  have h' : 3 ^ K < 2 ^ S := by exact_mod_cast h
  have h32 : 3 * K < 2 * S := by
    have h9 : 9 ^ K < 4 ^ S := by
      have := Nat.pow_lt_pow_left h' (show (2 : ℕ) ≠ 0 by norm_num)
      calc 9 ^ K = (3 ^ K) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
        _ < (2 ^ S) ^ 2 := this
        _ = 4 ^ S := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have h8 : 8 ^ K < 4 ^ S := lt_of_le_of_lt (Nat.pow_le_pow_left (by norm_num) K) h9
    have : 2 ^ (3 * K) < 2 ^ (2 * S) := by
      rw [pow_mul, pow_mul]; norm_num; exact h8
    exact (Nat.pow_lt_pow_iff_right (by norm_num)).mp this
  by_cases hS : 2 * K < S
  · -- Λ ≥ log 2 > 1/2
    have hS' : (2 * K + 1 : ℝ) ≤ S := by exact_mod_cast hS
    have hlog43 : 0 ≤ 2 * Real.log 2 - Real.log 3 := by
      have : Real.log 3 ≤ Real.log 4 := Real.log_le_log (by norm_num) (by norm_num)
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at this
      push_cast at this; linarith
    have hl2' := Real.log_two_gt_d9
    have h1 : (2 * K + 1 : ℝ) * Real.log 2 ≤ S * Real.log 2 :=
      mul_le_mul_of_nonneg_right hS' hl2.le
    have h2 : (0 : ℝ) ≤ K * (2 * Real.log 2 - Real.log 3) := mul_nonneg (by positivity) hlog43
    linarith
  · push_neg at hS
    have hex : ∃ k, Odd k ∧ 3 * K ≤ 4 * 101 ^ k :=
      ⟨2 * K + 1, ⟨K, rfl⟩, by
        have h0 : K < 101 ^ (2 * K + 1) := Nat.lt_pow_self (by norm_num) |>.trans_le
          (Nat.pow_le_pow_right (by norm_num) (by omega))
        generalize 101 ^ (2 * K + 1) = X at h0 ⊢
        omega⟩
    classical
    let k := Nat.find hex
    have hk : Odd k ∧ 3 * K ≤ 4 * 101 ^ k := Nat.find_spec hex
    have hk1 : 1 ≤ k := by obtain ⟨j, hj⟩ := hk.1; omega
    have hkK : 4 * 101 ^ k ≤ 30603 * K := by
      by_cases h1 : k = 1
      · rw [h1]; omega
      · have hk3 : 3 ≤ k := by obtain ⟨j, hj⟩ := hk.1; omega
        have hmin := Nat.find_min hex (show k - 2 < k by omega)
        have hodd : Odd (k - 2) := by
          obtain ⟨j, hj⟩ := hk.1; exact ⟨j - 1, by omega⟩
        have hlt : 4 * 101 ^ (k - 2) < 3 * K := by
          by_contra hc; push_neg at hc; exact hmin ⟨hodd, hc⟩
        have e : 101 ^ k = 10201 * 101 ^ (k - 2) := by
          have hk' : k = (k - 2) + 2 := by omega
          conv_lhs => rw [hk']
          rw [pow_add]; ring
        omega
    obtain ⟨D⟩ := data136 k hk.1
    have hmain := prop136 (S := S) D hk.2 hpos (by omega) (by omega)
    -- W^k ≤ ((30603/4) K)^(68/5)
    have hW0 : 0 ≤ W := W_pos.le
    have hWk : W ^ k ≤ ((101 : ℝ) ^ k) ^ ((68 : ℝ) / 5) := by
      have e : ((101 : ℝ) ^ ((68 : ℝ) / 5)) ^ k = ((101 : ℝ) ^ k) ^ ((68 : ℝ) / 5) := by
        rw [← Real.rpow_mul_natCast (by norm_num), ← Real.rpow_natCast_mul (by norm_num)]
        congr 1; ring
      rw [← e]
      exact pow_le_pow_left₀ hW0 W_le k
    have h101 : ((101 : ℝ) ^ k) ≤ (30603 / 4 : ℝ) * K := by
      have : ((4 * 101 ^ k : ℕ) : ℝ) ≤ ((30603 * K : ℕ) : ℝ) := by exact_mod_cast hkK
      push_cast at this; linarith
    have hpow : ((101 : ℝ) ^ k) ^ ((68 : ℝ) / 5) ≤ ((30603 / 4 : ℝ) * K) ^ ((68 : ℝ) / 5) :=
      Real.rpow_le_rpow (by positivity) h101 (by norm_num)
    have hsplit : ((30603 / 4 : ℝ) * K) ^ ((68 : ℝ) / 5) =
        (30603 / 4 : ℝ) ^ ((68 : ℝ) / 5) * (K : ℝ) ^ ((68 : ℝ) / 5) :=
      Real.mul_rpow (by norm_num) (by positivity)
    have hWk' : W ^ k ≤ (30603 / 4 : ℝ) ^ ((68 : ℝ) / 5) * (K : ℝ) ^ ((68 : ℝ) / 5) := by
      rw [← hsplit]; exact hWk.trans hpow
    have hWkpos : 0 < W ^ k := pow_pos W_pos k
    calc (1 / 2 / (30603 / 4 : ℝ) ^ ((68 : ℝ) / 5)) / (K : ℝ) ^ ((68 : ℝ) / 5)
        = 1 / (2 * ((30603 / 4 : ℝ) ^ ((68 : ℝ) / 5) * (K : ℝ) ^ ((68 : ℝ) / 5))) := by
          field_simp
      _ ≤ 1 / (2 * W ^ k) := by
          apply one_div_le_one_div_of_le (by positivity)
          linarith
      _ ≤ _ := hmain

/-- **Board form**: `10^(-53) / K^(68/5) ≤ S - K log₂ 3` when `1 ≤ K`, `3^K < 2^S`. -/
theorem erichou136_T1 (K S : ℕ) (hK : 1 ≤ K) (h : (3 : ℝ) ^ K < 2 ^ S) :
    (10 : ℝ) ^ (-53 : ℤ) / (K : ℝ) ^ ((68 : ℝ) / 5) ≤ (S : ℝ) - K * Real.logb 2 3 := by
  have hr := theorem1_136 hK h
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl2' := Real.log_two_lt_d9
  have hKr : 0 < (K : ℝ) ^ ((68 : ℝ) / 5) := by
    have : (0 : ℝ) < K := by exact_mod_cast hK
    positivity
  set y : ℝ := (30603 / 4 : ℝ) ^ ((68 : ℝ) / 5) with hy
  have hy0 : 0 < y := by positivity
  have hy5 : y ^ (5 : ℕ) = (30603 / 4 : ℝ) ^ (68 : ℕ) := by
    rw [hy, ← Real.rpow_mul_natCast (by norm_num), ← Real.rpow_natCast]; norm_num
  have hyB : y ≤ 10 ^ 53 / 1.3862943616 := by
    have h5 : y ^ (5 : ℕ) ≤ ((10 : ℝ) ^ 53 / 1.3862943616) ^ (5 : ℕ) := by
      rw [hy5]; norm_num
    exact (pow_le_pow_iff_left₀ hy0.le (by norm_num) (by norm_num)).mp h5
  -- 10^(-53) log 2 ≤ (1/2)/y
  have hc : (10 : ℝ) ^ (-53 : ℤ) * Real.log 2 ≤ 1 / 2 / y := by
    rw [le_div_iff₀ hy0]
    have : (10 : ℝ) ^ (-53 : ℤ) * Real.log 2 * y ≤ (10 : ℝ) ^ (-53 : ℤ) * 0.6931471808 *
        (10 ^ 53 / 1.3862943616) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left hl2'.le (by positivity)) hyB hy0.le
        (by positivity)
    have e : (10 : ℝ) ^ (-53 : ℤ) * 0.6931471808 * (10 ^ 53 / 1.3862943616) = 1 / 2 := by
      norm_num
    linarith
  have heq : (S : ℝ) - K * Real.logb 2 3 = (S * Real.log 2 - K * Real.log 3) / Real.log 2 := by
    rw [Real.logb]; field_simp
  rw [heq, le_div_iff₀ hl2]
  calc (10 : ℝ) ^ (-53 : ℤ) / (K : ℝ) ^ ((68 : ℝ) / 5) * Real.log 2
      = (10 : ℝ) ^ (-53 : ℤ) * Real.log 2 / (K : ℝ) ^ ((68 : ℝ) / 5) := by ring
    _ ≤ (1 / 2 / y) / (K : ℝ) ^ ((68 : ℝ) / 5) := div_le_div_of_nonneg_right hc hKr.le
    _ ≤ _ := hr

end CollatzConjecture.ErichouMeasure136
