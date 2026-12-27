import Mathlib
import Collatz.Community.Ledger.ErichouMeasureCore
import Collatz.Community.Ledger.ErichouLcmBound
import Collatz.Community.Ledger.ErichouPrimitive

/-!
# Erichou measure E: `S - K log₂ 3 ≥ 10^(-81)/K^61` whenever `2^S > 3^K` (Theorem 1 of n-2a64b6c495)

Unconditional. `ErichouMeasureCore` proves Theorem 1 from `∀ k odd, Data k`; this file builds
`Data k` at `n = 13k` from the landed parts:
* A `ErichouLcmBound.lcmUpTo_le_four_pow`: `M = lcm(1..13k) ≤ 4^(13k-1)`;
* C `ErichouPolyCoeffs.erp_dvd`, `erp_sign`, `erp_abs_le`: integrality `e^(13k) ∣ p_j e^j`
  (`e ∈ {8, 9, 12}`), the sign of `p_n`, and `|p_n| 10^n ≤ (18^5 19^7 20^2 22^12)^k`;
* B/D `ErichouPrimitive`: `I₁ = Φ(9) - Φ(8) < 0 < I₂ = Φ(12) - Φ(9)` and
  `|Φ(b) - Φ(a)| ≤ (b - a) t^k / 8`.
Here we add Lemma 3's `G` part (`M · G(e) ∈ ℤ`: each term is `q_j/(j-n)` with `|j-n| ≤ 13k`
dividing `M`), the numeric step `4^13 · 18^5 19^7 20^2 22^12 ≤ 3^61 · 10^13`, and `p_n ≠ 0`
(if `p_n = 0` then `M I₂ = M B₂` is an integer in `(0, 1)`).
-/

namespace CollatzConjecture.ErichouMeasureMain

open Finset ErichouLcmBound ErichouPolyCoeffs ErichouPrimitive CollatzConjecture.ErichouMeasureCore

theorem sum_int (S : Finset ℕ) (f : ℕ → ℝ) (h : ∀ j ∈ S, ∃ z : ℤ, f j = z) :
    ∃ z : ℤ, ∑ j ∈ S, f j = z := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a S ha ih =>
    obtain ⟨z₁, h₁⟩ := h a (mem_insert_self a S)
    obtain ⟨z₂, h₂⟩ := ih (fun j hj => h j (mem_insert_of_mem hj))
    exact ⟨z₁ + z₂, by rw [sum_insert ha, h₁, h₂]; push_cast; ring⟩

/-- One term of `M · G(e)` is an integer. -/
theorem term_int (k n j : ℕ) (hn : n = 13 * k) (hj : j ≠ n) (hj' : j ≤ 26 * k) (e : ℤ)
    (he : e = 8 ∨ e = 9 ∨ e = 12) :
    ∃ z : ℤ, (lcmUpTo (13 * k) : ℝ) *
      ((erp k j : ℝ) * (e : ℝ) ^ ((j : ℤ) - n) / (((j : ℤ) - n : ℤ) : ℝ)) = z := by
  obtain ⟨q, hq⟩ := erp_dvd k j e he
  have he0 : (e : ℝ) ≠ 0 := by rcases he with rfl | rfl | rfl <;> norm_num
  have h1 : (erp k j : ℝ) * (e : ℝ) ^ ((j : ℤ) - n) = q := by
    have hq' : (erp k j : ℝ) * (e : ℝ) ^ j = (e : ℝ) ^ (13 * k) * q := by exact_mod_cast hq
    rw [zpow_sub₀ he0, zpow_natCast, zpow_natCast, hn]
    have : (e : ℝ) ^ (13 * k) ≠ 0 := pow_ne_zero _ he0
    field_simp
    linear_combination hq'
  set d : ℤ := (j : ℤ) - n with hd
  have hd0 : d ≠ 0 := by omega
  have hdle : d.natAbs ≤ 13 * k := by omega
  have hd1 : 1 ≤ d.natAbs := by omega
  have hdvd : d ∣ (lcmUpTo (13 * k) : ℤ) := by
    have := dvd_lcmUpTo hd1 hdle
    exact Int.natAbs_dvd.mp (by exact_mod_cast this)
  obtain ⟨c, hc⟩ := hdvd
  refine ⟨c * q, ?_⟩
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd0
  have hcR : (lcmUpTo (13 * k) : ℝ) = d * c := by exact_mod_cast hc
  rw [mul_div_assoc', h1, hcR]
  push_cast
  field_simp

/-- Lemma 3, `G` part: `M · G(e) ∈ ℤ` for `e ∈ {8, 9, 12}`. -/
theorem G_int (k : ℕ) (e : ℤ) (he : e = 8 ∨ e = 9 ∨ e = 12) :
    ∃ z : ℤ, (lcmUpTo (13 * k) : ℝ) * erG k (13 * k) e = z := by
  unfold erG
  rw [mul_sum]
  apply sum_int
  intro j hj
  have hjn : j ≠ 13 * k := (mem_erase.mp hj).1
  have hjle : j ≤ 26 * k := by have := (mem_erase.mp hj).2; rw [mem_range] at this; omega
  exact term_int k (13 * k) j rfl hjn hjle e he

/-- The data of `ErichouMeasureCore` at every odd `k`. -/
theorem data (k : ℕ) (hk : Odd k) : Nonempty (Data k) := by
  have hk1 : 1 ≤ k := by obtain ⟨j, hj⟩ := hk; omega
  have hn26 : 13 * k ≤ 26 * k := by omega
  set n := 13 * k with hn
  set M := lcmUpTo n with hM
  set p := erp k n with hp
  have hMpos : 0 < M := Nat.pos_of_ne_zero (lcmUpTo_ne_zero n)
  have hMle : (M : ℝ) ≤ 4 ^ (n - 1) := by
    have := lcmUpTo_le_four_pow n (by omega)
    exact_mod_cast this
  have hMR : (0 : ℝ) < M := by exact_mod_cast hMpos
  -- the linear forms
  have hlog98 : Real.log 9 - Real.log 8 = θ₁ := by
    rw [θ₁, Real.log_div (by norm_num) (by norm_num)]
  have hlog43 : Real.log 12 - Real.log 9 = θ₂ := by
    rw [θ₂, show (4 : ℝ) / 3 = 12 / 9 by norm_num, Real.log_div (by norm_num) (by norm_num)]
  have hI₁ : erPhi k n 9 - erPhi k n 8 = p * θ₁ + (erG k n 9 - erG k n 8) := by
    rw [erPhi_eq, erPhi_eq, ← hlog98]; ring
  have hI₂ : erPhi k n 12 - erPhi k n 9 = p * θ₂ + (erG k n 12 - erG k n 9) := by
    rw [erPhi_eq, erPhi_eq, ← hlog43]; ring
  -- integrality
  obtain ⟨g8, hg8⟩ := G_int k 8 (Or.inl rfl)
  obtain ⟨g9, hg9⟩ := G_int k 9 (Or.inr (Or.inl rfl))
  obtain ⟨g12, hg12⟩ := G_int k 12 (Or.inr (Or.inr rfl))
  push_cast at hg8 hg9 hg12
  have int₁ : ∃ z : ℤ, (M : ℝ) * (erG k n 9 - erG k n 8) = z :=
    ⟨g9 - g8, by rw [mul_sub, hg9, hg8]; push_cast; ring⟩
  have int₂ : ∃ z : ℤ, (M : ℝ) * (erG k n 12 - erG k n 9) = z :=
    ⟨g12 - g9, by rw [mul_sub, hg12, hg9]; push_cast; ring⟩
  -- signs and sizes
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
  -- |p| 4^(13k) ≤ 3^(61k)
  have hple : |(p : ℝ)| * 4 ^ n ≤ 3 ^ (61 * k) := by
    have h1 : |(p : ℝ)| * 10 ^ n ≤ ((8685001411808554998999240199372800 : ℝ)) ^ k := by
      have := erp_abs_le k n
      have h' : ((|p| * 10 ^ n : ℤ) : ℝ) ≤ (((18^5*19^7*20^2*22^12 : ℤ) ^ k : ℤ) : ℝ) := by
        exact_mod_cast this
      push_cast at h'
      exact h'
    have hc : (4 : ℝ) ^ 13 * 8685001411808554998999240199372800 ≤ 3 ^ 61 * 10 ^ 13 := by norm_num
    have h10 : (0 : ℝ) < 10 ^ n := by positivity
    have h2 : |(p : ℝ)| * 4 ^ n * 10 ^ n ≤ 3 ^ (61 * k) * 10 ^ n := by
      calc |(p : ℝ)| * 4 ^ n * 10 ^ n = (|(p : ℝ)| * 10 ^ n) * 4 ^ n := by ring
        _ ≤ (8685001411808554998999240199372800 : ℝ) ^ k * 4 ^ n :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = ((4 : ℝ) ^ 13 * 8685001411808554998999240199372800) ^ k := by rw [hn, pow_mul, mul_pow]; ring
        _ ≤ ((3 : ℝ) ^ 61 * 10 ^ 13) ^ k := pow_le_pow_left₀ (by positivity) hc k
        _ = 3 ^ (61 * k) * 10 ^ n := by rw [hn, mul_pow, ← pow_mul, ← pow_mul]
    exact le_of_mul_le_mul_right h2 h10
  -- p < 0: p ≤ 0 by the sign lemma, p ≠ 0 since M I₂ would be an integer in (0, 1)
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
        have ht : (0 : ℝ) < tt ^ k := pow_pos (by norm_num [tt]) k
        have hpow : (4 : ℝ) ^ (n - 1) * tt ^ k < 1 := by
          have e : n = (n - 1) + 1 := by omega
          have h4 : (4 : ℝ) ^ n * tt ^ k = 1 / 3 ^ k := by
            rw [tt, div_pow, one_pow, mul_pow, hn, pow_mul]; field_simp
          have h4' : (4 : ℝ) ^ n = 4 ^ (n - 1) * 4 := by rw [← pow_succ, ← e]
          have h3 : (1 : ℝ) ≤ 3 ^ k := one_le_pow₀ (by norm_num)
          rw [h4'] at h4
          have : (4 : ℝ) ^ (n - 1) * tt ^ k = 1 / (4 * 3 ^ k) := by
            field_simp; field_simp at h4; linarith
          rw [this, div_lt_one (by positivity)]; linarith
        calc (M : ℝ) * (erPhi k n 12 - erPhi k n 9) ≤ 4 ^ (n - 1) * (3 * tt ^ k / 8) :=
              mul_le_mul hMle hI2le hI2pos.le (by positivity)
          _ = 3 / 8 * (4 ^ (n - 1) * tt ^ k) := by ring
          _ < 1 := by linarith
      have : (0 : ℤ) < z := by exact_mod_cast hpos
      have : z < 1 := by exact_mod_cast hlt
      omega
  exact ⟨Data.mk M p (erG k n 9 - erG k n 8) (erG k n 12 - erG k n 9)
    (erPhi k n 9 - erPhi k n 8) (erPhi k n 12 - erPhi k n 9) hMpos hMle hI₁ hI₂ int₁ int₂
    hI1neg hI2pos hI1le hI2le hpneg hple⟩

/-- **Theorem 1 (erichou_T1)**: `10^(-81) / K^61 ≤ S - K log₂ 3` when `1 ≤ K`, `3^K < 2^S`. -/
theorem erichou_T1 (K S : ℕ) (hK : 1 ≤ K) (h : (3 : ℝ) ^ K < 2 ^ S) :
    (10 : ℝ) ^ (-81 : ℤ) / (K : ℝ) ^ (61 : ℝ) ≤ (S : ℝ) - K * Real.logb 2 3 :=
  erichou_T1_of_data data K S hK h

/-- `erichou_theorem1`: `2 / (3K)^61 ≤ S log 2 - K log 3`. -/
theorem erichou_theorem1 (K S : ℕ) (hK : 1 ≤ K) (h : 3 ^ K < 2 ^ S) :
    2 / ((3 : ℝ) * K) ^ 61 ≤ S * Real.log 2 - K * Real.log 3 :=
  theorem1 data hK h

/-- The shape consumed by `LevelPeakBound.one_sided_switch_count`:
`(2/3^61) / K^61 ≤ S log 2 - K log 3` (rpow in `K`). -/
theorem erichou_T1_rpow (K S : ℕ) (hK : 1 ≤ K) (h : (3 : ℝ) ^ K < 2 ^ S) :
    (2 / 3 ^ 61) / (K : ℝ) ^ (61 : ℝ) ≤ S * Real.log 2 - K * Real.log 3 :=
  theorem1_rpow data hK h

end CollatzConjecture.ErichouMeasureMain
