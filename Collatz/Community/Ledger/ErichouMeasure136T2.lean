import Mathlib
import Collatz.Community.Ledger.ErichouMeasure136

/-!
# Erichou measure, the other side (`2^S < 3^K`), and the two-sided form, `μ = 68/5`

Theorem T2 of n-71f0d523c9 (pole order `n + 2`, i.e. the landed primitive `erPhi k n` at
`n = 13k + 1`): for `K ≥ 1` and `2^S < 3^K`,
`K log 3 - S log 2 ≥ (25/1098) / (5600349/80)^(68/5) / K^(68/5)`  (`theorem2_136`).
Changes against T1 (`ErichouMeasure136`):
* the Laurent terms are `q/(e (j - n))`, so `M = 72 · lcm(1..13k+1)` clears them (`G_int2`);
* `|F| ≤ t^k / 8^2` (`ErichouPrimitive.erPhi_diff_le` at `n + 1 - 13k = 2`);
* `p_n ≥ 0` (`n` even), and `p_n ≠ 0` since otherwise `M I₂` is an integer in `(0, 1)`;
* `J = E + M p_n |Λ|`, `E ≤ (549/160) K / 101^k ≤ 1/2` for the least odd `k` with
  `549 K ≤ 80 · 101^k`, `M p_n ≤ (1098/50) W^k`.
The case `2S ≤ 3K` is direct (`|Λ| ≥ log(9/8)/2`).

With T1 this gives the board's two-sided form (`two_sided_136`):
`10^(-68) / q^(68/5) ≤ |q log₂ 3 - p|` for all `q ≥ 1`, `p ∈ ℤ`, the shape of the `hIM` hypotheses.
No open step is proved here.
-/

namespace CollatzConjecture.ErichouMeasure136T2

open Finset ErichouLcmBound ErichouPolyCoeffs ErichouPrimitive
  CollatzConjecture.ErichouMeasureCore CollatzConjecture.ErichouMeasureMain
  CollatzConjecture.ErichouMeasure136

set_option maxRecDepth 20000

/-- One Laurent term at pole order `n + 1 = 13k + 2`, times `72 · lcm(1..n)`, is an integer. -/
theorem term_int2 (k n j : ℕ) (hn : n = 13 * k + 1) (hj : j ≠ n) (hj' : j ≤ 26 * k) (e : ℤ)
    (he : e = 8 ∨ e = 9 ∨ e = 12) :
    ∃ z : ℤ, (72 * (lcmUpTo n : ℝ)) *
      ((erp k j : ℝ) * (e : ℝ) ^ ((j : ℤ) - n) / (((j : ℤ) - n : ℤ) : ℝ)) = z := by
  obtain ⟨q, hq⟩ := erp_dvd k j e he
  have he0 : (e : ℝ) ≠ 0 := by rcases he with rfl | rfl | rfl <;> norm_num
  have h0 : (erp k j : ℝ) * (e : ℝ) ^ ((j : ℤ) - (13 * k : ℕ)) = q := by
    have hq' : (erp k j : ℝ) * (e : ℝ) ^ j = (e : ℝ) ^ (13 * k) * q := by exact_mod_cast hq
    rw [zpow_sub₀ he0, zpow_natCast, zpow_natCast]
    have : (e : ℝ) ^ (13 * k) ≠ 0 := pow_ne_zero _ he0
    field_simp
    linear_combination hq'
  have h1 : (erp k j : ℝ) * (e : ℝ) ^ ((j : ℤ) - n) * e = q := by
    rw [← h0, mul_assoc, ← zpow_add_one₀ he0]
    congr 2
    rw [hn]; push_cast; ring
  set d : ℤ := (j : ℤ) - n with hd
  have hd0 : d ≠ 0 := by omega
  have hdle : d.natAbs ≤ n := by omega
  have hd1 : 1 ≤ d.natAbs := by omega
  have hdvd : d ∣ (lcmUpTo n : ℤ) := by
    have := dvd_lcmUpTo hd1 hdle
    exact Int.natAbs_dvd.mp (by exact_mod_cast this)
  obtain ⟨c, hc⟩ := hdvd
  obtain ⟨f, hf⟩ : e ∣ 72 := by rcases he with rfl | rfl | rfl <;> norm_num
  refine ⟨f * c * q, ?_⟩
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd0
  have hcR : (lcmUpTo n : ℝ) = d * c := by exact_mod_cast hc
  have h72 : (72 : ℝ) = e * f := by exact_mod_cast hf
  rw [hcR, h72]
  push_cast
  rw [← h1]
  field_simp

/-- `72 · lcm(1..n) · G(e) ∈ ℤ` at `n = 13k + 1`, `e ∈ {8, 9, 12}`. -/
theorem G_int2 (k : ℕ) (e : ℤ) (he : e = 8 ∨ e = 9 ∨ e = 12) :
    ∃ z : ℤ, (72 * (lcmUpTo (13 * k + 1) : ℝ)) * erG k (13 * k + 1) e = z := by
  unfold erG
  rw [mul_sum]
  apply sum_int
  intro j hj
  have hjn : j ≠ 13 * k + 1 := (mem_erase.mp hj).1
  have hjle : j ≤ 26 * k := by have := (mem_erase.mp hj).2; rw [mem_range] at this; omega
  exact term_int2 k (13 * k + 1) j rfl hjn hjle e he

/-- The outputs of steps 1-6 at pole order `13k + 2`. -/
structure Data2 (k : ℕ) where
  M : ℕ
  p : ℤ
  B₁ : ℝ
  B₂ : ℝ
  I₁ : ℝ
  I₂ : ℝ
  M_pos : 0 < M
  M_le : (M : ℝ) ≤ 72 * (61 / 20) ^ (13 * k + 1)
  hI₁ : I₁ = p * θ₁ + B₁
  hI₂ : I₂ = p * θ₂ + B₂
  int₁ : ∃ z : ℤ, (M : ℝ) * B₁ = z
  int₂ : ∃ z : ℤ, (M : ℝ) * B₂ = z
  I₁_neg : I₁ < 0
  I₂_pos : 0 < I₂
  I₁_le : -I₁ ≤ tt ^ k / 64
  I₂_le : I₂ ≤ 3 * tt ^ k / 64
  p_pos : 0 < p
  p_le : |(p : ℝ)| * 10 ^ (13 * k + 1) ≤ (8685001411808554998999240199372800 : ℝ) ^ k

/-- `72 (61/20)^(13k+1) t^k ≤ (1098/5) / 101^k`. -/
theorem M_rate (k : ℕ) :
    72 * ((61 : ℝ) / 20) ^ (13 * k + 1) * tt ^ k ≤ 1098 / 5 * (1 / 101) ^ k := by
  have h := rate k
  have e : 72 * ((61 : ℝ) / 20) ^ (13 * k + 1) * tt ^ k =
      1098 / 5 * (((61 : ℝ) / 20) ^ (13 * k) * tt ^ k) := by rw [pow_succ]; ring
  rw [e]
  exact mul_le_mul_of_nonneg_left h (by norm_num)

/-- Proposition 7 on the side `2^S < 3^K`, `a = 2S - 3K ≥ 1`. -/
theorem prop2 {k K S : ℕ} (D : Data2 k) (hK : 549 * K ≤ 80 * 101 ^ k)
    (hneg : 0 < K * Real.log 3 - S * Real.log 2)
    (ha : 1 ≤ 2 * (S : ℤ) - 3 * K) (hb : 0 ≤ 2 * (K : ℤ) - S) (h3ab : 5 * S ≤ 8 * K) :
    25 / 1098 / W ^ k ≤ K * Real.log 3 - S * Real.log 2 := by
  set Λ' := K * Real.log 3 - S * Real.log 2 with hΛ'
  set a : ℤ := 2 * S - 3 * K
  set b : ℤ := 2 * K - S
  obtain ⟨z₁, hz₁⟩ := D.int₁
  obtain ⟨z₂, hz₂⟩ := D.int₂
  have hM : (0 : ℝ) < D.M := by exact_mod_cast D.M_pos
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hb' : (0 : ℝ) ≤ b := by exact_mod_cast hb
  set E : ℝ := D.M * (a * D.I₂ - b * D.I₁)
  set J : ℤ := a * z₂ - b * z₁
  have hform : Λ' = -((a : ℝ) * θ₂ - (b : ℝ) * θ₁) := by rw [form_eq S K]; ring
  have hEJ : E = -(D.M * D.p * Λ') + J := by
    simp only [E, J, D.hI₁, D.hI₂]
    push_cast
    rw [← hz₁, ← hz₂, hform]
    ring
  have ht : 0 < tt := by norm_num [tt]
  have htk : 0 < tt ^ k := pow_pos ht k
  have hsum : (a : ℝ) * D.I₂ - b * D.I₁ ≤ (3 * a + b) * tt ^ k / 64 := by
    have h1 : (a : ℝ) * D.I₂ ≤ a * (3 * tt ^ k / 64) :=
      mul_le_mul_of_nonneg_left D.I₂_le (by linarith)
    have h2 : (b : ℝ) * (-D.I₁) ≤ b * (tt ^ k / 64) := mul_le_mul_of_nonneg_left D.I₁_le hb'
    nlinarith
  have h3ab' : (3 * a + b : ℝ) ≤ K := by
    have : 3 * a + b ≤ (K : ℤ) := by simp only [a, b]; omega
    exact_mod_cast this
  have hE : E ≤ 1 / 2 := by
    have hK' : (549 * K : ℝ) ≤ 80 * 101 ^ k := by exact_mod_cast hK
    have hK0 : (0 : ℝ) ≤ K / 64 := by positivity
    calc E ≤ D.M * ((3 * a + b) * tt ^ k / 64) := mul_le_mul_of_nonneg_left hsum hM.le
      _ ≤ (72 * (61 / 20) ^ (13 * k + 1)) * (K * tt ^ k / 64) := by
          apply mul_le_mul D.M_le _ (by positivity) (by positivity)
          gcongr
      _ = K / 64 * (72 * (61 / 20) ^ (13 * k + 1) * tt ^ k) := by ring
      _ ≤ K / 64 * (1098 / 5 * (1 / 101) ^ k) := mul_le_mul_of_nonneg_left (M_rate k) hK0
      _ = 549 * K / (160 * 101 ^ k) := by rw [div_pow, one_pow]; ring
      _ ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hp : (0 : ℝ) < D.p := by exact_mod_cast D.p_pos
  have hE0 : 0 < E := by
    have : 0 < (a : ℝ) * D.I₂ - b * D.I₁ := by
      have h1 : 0 < (a : ℝ) * D.I₂ := mul_pos (by linarith) D.I₂_pos
      have h2 : (b : ℝ) * D.I₁ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb' D.I₁_neg.le
      linarith
    exact mul_pos hM this
  have hJpos : (0 : ℝ) < J := by
    have : (J : ℝ) = E + D.M * D.p * Λ' := by rw [hEJ]; ring
    rw [this]
    have : 0 < D.M * D.p * Λ' := mul_pos (mul_pos hM hp) hneg
    linarith
  have hJ1 : (1 : ℝ) ≤ J := by
    have : (0 : ℤ) < J := by exact_mod_cast hJpos
    exact_mod_cast this
  have hkey : 1 / 2 ≤ D.M * D.p * Λ' := by
    have : (J : ℝ) = E + D.M * D.p * Λ' := by rw [hEJ]; ring
    linarith
  -- M p ≤ (1098/50) W^k
  have hMp : (D.M : ℝ) * D.p ≤ 1098 / 50 * W ^ k := by
    have h10 : (0 : ℝ) < 10 ^ (13 * k + 1) := by positivity
    have habs : |(D.p : ℝ)| = D.p := abs_of_pos hp
    have hpd : (D.p : ℝ) ≤ (8685001411808554998999240199372800 : ℝ) ^ k / 10 ^ (13 * k + 1) := by
      rw [le_div_iff₀ h10, ← habs]; exact D.p_le
    calc (D.M : ℝ) * D.p
        ≤ (72 * (61 / 20) ^ (13 * k + 1)) *
            ((8685001411808554998999240199372800 : ℝ) ^ k / 10 ^ (13 * k + 1)) :=
          mul_le_mul D.M_le hpd hp.le (by positivity)
      _ = 1098 / 50 * W ^ k := by
          simp only [W, div_pow, mul_pow, pow_succ, pow_mul]; ring
  have hW := W_pos
  have hWk : 0 < W ^ k := pow_pos hW k
  rw [div_div, div_le_iff₀ (by positivity)]
  have := mul_le_mul_of_nonneg_right hMp hneg.le
  nlinarith

/-- The data at pole order `13k + 2`, every odd `k`. -/
theorem data2 (k : ℕ) (hk : Odd k) : Nonempty (Data2 k) := by
  have hk1 : 1 ≤ k := by obtain ⟨j, hj⟩ := hk; omega
  have hn26 : 13 * k + 1 ≤ 26 * k := by omega
  have hn13 : 13 * k ≤ 13 * k + 1 := by omega
  set n := 13 * k + 1 with hn
  set M := 72 * lcmUpTo n with hM
  set p := erp k n with hp
  have hMpos : 0 < M := by
    have := Nat.pos_of_ne_zero (lcmUpTo_ne_zero n); omega
  have hMle : (M : ℝ) ≤ 72 * (61 / 20) ^ n := by
    have := lcmBound_61_20 n (by omega)
    rw [one_mul] at this
    rw [hM]; push_cast
    linarith
  have hMR : (0 : ℝ) < M := by exact_mod_cast hMpos
  have hlog98 : Real.log 9 - Real.log 8 = θ₁ := by
    rw [θ₁, Real.log_div (by norm_num) (by norm_num)]
  have hlog43 : Real.log 12 - Real.log 9 = θ₂ := by
    rw [θ₂, show (4 : ℝ) / 3 = 12 / 9 by norm_num, Real.log_div (by norm_num) (by norm_num)]
  have hI₁ : erPhi k n 9 - erPhi k n 8 = p * θ₁ + (erG k n 9 - erG k n 8) := by
    rw [erPhi_eq, erPhi_eq, ← hlog98]; ring
  have hI₂ : erPhi k n 12 - erPhi k n 9 = p * θ₂ + (erG k n 12 - erG k n 9) := by
    rw [erPhi_eq, erPhi_eq, ← hlog43]; ring
  obtain ⟨g8, hg8⟩ := G_int2 k 8 (Or.inl rfl)
  obtain ⟨g9, hg9⟩ := G_int2 k 9 (Or.inr (Or.inl rfl))
  obtain ⟨g12, hg12⟩ := G_int2 k 12 (Or.inr (Or.inr rfl))
  push_cast at hg8 hg9 hg12
  have hMcast : (M : ℝ) = 72 * (lcmUpTo n : ℝ) := by rw [hM]; push_cast; ring
  have int₁ : ∃ z : ℤ, (M : ℝ) * (erG k n 9 - erG k n 8) = z :=
    ⟨g9 - g8, by rw [hMcast, mul_sub, hg9, hg8]; push_cast; ring⟩
  have int₂ : ∃ z : ℤ, (M : ℝ) * (erG k n 12 - erG k n 9) = z :=
    ⟨g12 - g9, by rw [hMcast, mul_sub, hg12, hg9]; push_cast; ring⟩
  have hI1neg : erPhi k n 9 - erPhi k n 8 < 0 := by linarith [erI1_neg k n hn26 hk]
  have hI2pos : 0 < erPhi k n 12 - erPhi k n 9 := by linarith [erI2_pos k n hn26]
  have hexp : n + 1 - 13 * k = 2 := by omega
  have hd1 := erPhi_diff_le k n hn13 hn26 (a := 8) (b := 9) le_rfl (by norm_num) (by norm_num)
  have hd2 := erPhi_diff_le k n hn13 hn26 (a := 9) (b := 12) (by norm_num) (by norm_num)
    (by norm_num)
  rw [hexp] at hd1 hd2
  have e1 : (9 : ℝ) - 8 = 1 := by norm_num
  have e3 : (12 : ℝ) - 9 = 3 := by norm_num
  rw [e1, one_mul] at hd1
  rw [e3] at hd2
  have h82 : (8 : ℝ) ^ 2 = 64 := by norm_num
  rw [h82] at hd1 hd2
  have hI1le : -(erPhi k n 9 - erPhi k n 8) ≤ tt ^ k / 64 := by
    unfold tt; linarith [neg_le_abs (erPhi k n 9 - erPhi k n 8)]
  have hI2le : erPhi k n 12 - erPhi k n 9 ≤ 3 * tt ^ k / 64 := by
    unfold tt
    have : 3 * ((1 / (3 * 4 ^ 13) : ℝ) ^ k / 64) = 3 * (1 / (3 * 4 ^ 13) : ℝ) ^ k / 64 := by ring
    linarith [le_abs_self (erPhi k n 12 - erPhi k n 9)]
  have hple : |(p : ℝ)| * 10 ^ n ≤ (8685001411808554998999240199372800 : ℝ) ^ k := by
    have := erp_abs_le k n
    have h' : ((|p| * 10 ^ n : ℤ) : ℝ) ≤ (((18^5*19^7*20^2*22^12 : ℤ) ^ k : ℤ) : ℝ) := by
      exact_mod_cast this
    push_cast at h'
    exact h'
  have hpnonneg : 0 ≤ p := by
    have hs := erp_sign k n
    have heven : Even n := by
      rw [hn]; obtain ⟨j, hj⟩ := hk; exact ⟨13 * j + 7, by omega⟩
    rw [heven.neg_one_pow] at hs
    linarith
  have hppos : 0 < p := by
    rcases lt_or_eq_of_le hpnonneg with h | h
    · exact h
    · exfalso
      obtain ⟨z, hz⟩ := int₂
      have hpR : (p : ℝ) = 0 := by exact_mod_cast h.symm
      have hMI : (M : ℝ) * (erPhi k n 12 - erPhi k n 9) = z := by
        rw [hI₂, hpR, zero_mul, zero_add, hz]
      have hpos : (0 : ℝ) < z := by rw [← hMI]; exact mul_pos hMR hI2pos
      have hlt : (z : ℝ) < 1 := by
        rw [← hMI]
        have hr := M_rate k
        have h101 : ((1 : ℝ) / 101) ^ k ≤ 1 / 101 := by
          calc ((1 : ℝ) / 101) ^ k ≤ (1 / 101) ^ 1 :=
                pow_le_pow_of_le_one (by norm_num) (by norm_num) hk1
            _ = 1 / 101 := pow_one _
        calc (M : ℝ) * (erPhi k n 12 - erPhi k n 9) ≤ (72 * (61 / 20) ^ n) * (3 * tt ^ k / 64) :=
              mul_le_mul hMle hI2le hI2pos.le (by positivity)
          _ = 3 / 64 * (72 * (61 / 20) ^ (13 * k + 1) * tt ^ k) := by rw [hn]; ring
          _ < 1 := by nlinarith
      have : (0 : ℤ) < z := by exact_mod_cast hpos
      have : z < 1 := by exact_mod_cast hlt
      omega
  exact ⟨Data2.mk M p (erG k n 9 - erG k n 8) (erG k n 12 - erG k n 9)
    (erPhi k n 9 - erPhi k n 8) (erPhi k n 12 - erPhi k n 9) hMpos hMle hI₁ hI₂ int₁ int₂
    hI1neg hI2pos hI1le hI2le hppos hple⟩

/-- **Theorem T2, `μ = 68/5`**: `(25/1098)/(5600349/80)^(68/5) / K^(68/5) ≤ K log 3 - S log 2`
whenever `1 ≤ K` and `2^S < 3^K`. -/
theorem theorem2_136 {K S : ℕ} (hK : 1 ≤ K) (h : (2 : ℝ) ^ S < 3 ^ K) :
    (25 / 1098 / (5600349 / 80 : ℝ) ^ ((68 : ℝ) / 5)) / (K : ℝ) ^ ((68 : ℝ) / 5) ≤
      K * Real.log 3 - S * Real.log 2 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hneg : 0 < K * Real.log 3 - S * Real.log 2 := by
    have := Real.log_lt_log (by positivity) h
    rw [Real.log_pow, Real.log_pow] at this
    linarith
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hKpow : (1 : ℝ) ≤ (K : ℝ) ^ ((68 : ℝ) / 5) := Real.one_le_rpow hKr (by norm_num)
  have hCpow : (1 : ℝ) ≤ (5600349 / 80 : ℝ) ^ ((68 : ℝ) / 5) :=
    Real.one_le_rpow (by norm_num) (by norm_num)
  have hc_le : (25 / 1098 / (5600349 / 80 : ℝ) ^ ((68 : ℝ) / 5)) / (K : ℝ) ^ ((68 : ℝ) / 5) ≤
      25 / 1098 := by
    have h1 : 25 / 1098 / (5600349 / 80 : ℝ) ^ ((68 : ℝ) / 5) ≤ 25 / 1098 :=
      div_le_self (by norm_num) hCpow
    exact (div_le_self (by positivity) hKpow).trans h1
  have h' : 2 ^ S < 3 ^ K := by exact_mod_cast h
  have h58 : 5 * S < 8 * K := by
    have h5 : (2 ^ S) ^ 5 < (3 ^ K) ^ 5 := Nat.pow_lt_pow_left h' (by norm_num)
    have e1 : (2 ^ S) ^ 5 = 2 ^ (5 * S) := by rw [← pow_mul, mul_comm]
    have e2 : (3 ^ K) ^ 5 = 243 ^ K := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have h6 : 243 ^ K ≤ 2 ^ (8 * K) := by
      rw [pow_mul]; exact Nat.pow_le_pow_left (by norm_num) K
    rw [e1, e2] at h5
    exact (Nat.pow_lt_pow_iff_right (by norm_num)).mp (lt_of_lt_of_le h5 h6)
  by_cases hS : 2 * S ≤ 3 * K
  · -- |Λ| ≥ log(9/8)/2 ≥ 1/18 > 25/1098
    have hS' : (2 * S : ℝ) ≤ 3 * K := by exact_mod_cast hS
    have hlog98 : (1 : ℝ) / 9 ≤ 2 * Real.log 3 - 3 * Real.log 2 := by
      have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 9 / 8)
      rw [Real.log_div (by norm_num) (by norm_num),
        show (9 : ℝ) = 3 ^ 2 by norm_num, show (8 : ℝ) = 2 ^ 3 by norm_num,
        Real.log_pow, Real.log_pow] at this
      push_cast at this; norm_num at this; linarith
    have h1 : (2 * S : ℝ) * Real.log 2 ≤ 3 * K * Real.log 2 := mul_le_mul_of_nonneg_right hS' hl2.le
    have h2 : (K : ℝ) * (1 / 9) ≤ K * (2 * Real.log 3 - 3 * Real.log 2) :=
      mul_le_mul_of_nonneg_left hlog98 (by positivity)
    have : (1 : ℝ) / 18 ≤ K * Real.log 3 - S * Real.log 2 := by nlinarith
    have : (25 : ℝ) / 1098 ≤ 1 / 18 := by norm_num
    linarith
  · push_neg at hS
    have hex : ∃ k, Odd k ∧ 549 * K ≤ 80 * 101 ^ k :=
      ⟨2 * K + 1, ⟨K, rfl⟩, by
        have h0 : K < 101 ^ (2 * K) := Nat.lt_pow_self (by norm_num) |>.trans_le
          (Nat.pow_le_pow_right (by norm_num) (by omega))
        have e : 101 ^ (2 * K + 1) = 101 * 101 ^ (2 * K) := by rw [pow_succ]; ring
        rw [e]
        generalize 101 ^ (2 * K) = X at h0 ⊢
        omega⟩
    classical
    let k := Nat.find hex
    have hk : Odd k ∧ 549 * K ≤ 80 * 101 ^ k := Nat.find_spec hex
    have hk1 : 1 ≤ k := by obtain ⟨j, hj⟩ := hk.1; omega
    have hkK : 80 * 101 ^ k ≤ 5600349 * K := by
      by_cases h1 : k = 1
      · rw [h1]; omega
      · have hk3 : 3 ≤ k := by obtain ⟨j, hj⟩ := hk.1; omega
        have hmin := Nat.find_min hex (show k - 2 < k by omega)
        have hodd : Odd (k - 2) := by
          obtain ⟨j, hj⟩ := hk.1; exact ⟨j - 1, by omega⟩
        have hlt : 80 * 101 ^ (k - 2) < 549 * K := by
          by_contra hc; push_neg at hc; exact hmin ⟨hodd, hc⟩
        have e : 101 ^ k = 10201 * 101 ^ (k - 2) := by
          have hk' : k = (k - 2) + 2 := by omega
          conv_lhs => rw [hk']
          rw [pow_add]; ring
        omega
    obtain ⟨D⟩ := data2 k hk.1
    have hmain := prop2 (S := S) D hk.2 hneg (by omega) (by omega) h58.le
    have hW0 : 0 ≤ W := W_pos.le
    have hWk : W ^ k ≤ ((101 : ℝ) ^ k) ^ ((68 : ℝ) / 5) := by
      have e : ((101 : ℝ) ^ ((68 : ℝ) / 5)) ^ k = ((101 : ℝ) ^ k) ^ ((68 : ℝ) / 5) := by
        rw [← Real.rpow_mul_natCast (by norm_num), ← Real.rpow_natCast_mul (by norm_num)]
        congr 1; ring
      rw [← e]
      exact pow_le_pow_left₀ hW0 W_le k
    have h101 : ((101 : ℝ) ^ k) ≤ (5600349 / 80 : ℝ) * K := by
      have : ((80 * 101 ^ k : ℕ) : ℝ) ≤ ((5600349 * K : ℕ) : ℝ) := by exact_mod_cast hkK
      push_cast at this; linarith
    have hpow : ((101 : ℝ) ^ k) ^ ((68 : ℝ) / 5) ≤ ((5600349 / 80 : ℝ) * K) ^ ((68 : ℝ) / 5) :=
      Real.rpow_le_rpow (by positivity) h101 (by norm_num)
    have hsplit : ((5600349 / 80 : ℝ) * K) ^ ((68 : ℝ) / 5) =
        (5600349 / 80 : ℝ) ^ ((68 : ℝ) / 5) * (K : ℝ) ^ ((68 : ℝ) / 5) :=
      Real.mul_rpow (by norm_num) (by positivity)
    have hWk' : W ^ k ≤ (5600349 / 80 : ℝ) ^ ((68 : ℝ) / 5) * (K : ℝ) ^ ((68 : ℝ) / 5) := by
      rw [← hsplit]; exact hWk.trans hpow
    have hWkpos : 0 < W ^ k := pow_pos W_pos k
    calc (25 / 1098 / (5600349 / 80 : ℝ) ^ ((68 : ℝ) / 5)) / (K : ℝ) ^ ((68 : ℝ) / 5)
        = 25 / 1098 / ((5600349 / 80 : ℝ) ^ ((68 : ℝ) / 5) * (K : ℝ) ^ ((68 : ℝ) / 5)) := by
          rw [div_div]
      _ ≤ 25 / 1098 / W ^ k := div_le_div_of_nonneg_left (by norm_num) hWkpos hWk'
      _ ≤ _ := hmain

/-- **Two-sided board form**: `10^(-68) / q^(68/5) ≤ |q log₂ 3 - p|` for `q ≥ 1`, `p ∈ ℤ`. -/
theorem two_sided_136 (q : ℕ) (hq : 1 ≤ q) (p : ℤ) :
    (10 : ℝ) ^ (-68 : ℤ) / (q : ℝ) ^ ((68 : ℝ) / 5) ≤ |(q : ℝ) * Real.logb 2 3 - p| := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl2' := Real.log_two_lt_d9
  have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hqpow : 0 < (q : ℝ) ^ ((68 : ℝ) / 5) := by positivity
  have hqpow1 : (1 : ℝ) ≤ (q : ℝ) ^ ((68 : ℝ) / 5) := Real.one_le_rpow hqr (by norm_num)
  have hlog23 : 1 < Real.logb 2 3 := by
    rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by norm_num)]; norm_num
  have hsmall : (10 : ℝ) ^ (-68 : ℤ) / (q : ℝ) ^ ((68 : ℝ) / 5) ≤ 10 ^ (-68 : ℤ) :=
    div_le_self (by positivity) hqpow1
  rcases le_or_gt p 0 with hp0 | hp0
  · -- p ≤ 0: the distance is at least log₂ 3 > 1
    have hpR : (p : ℝ) ≤ 0 := by exact_mod_cast hp0
    have : (1 : ℝ) ≤ (q : ℝ) * Real.logb 2 3 - p := by nlinarith
    rw [abs_of_pos (by linarith)]
    have : (10 : ℝ) ^ (-68 : ℤ) ≤ 1 := by norm_num
    linarith
  · obtain ⟨S, rfl⟩ : ∃ S : ℕ, p = S := ⟨p.toNat, (Int.toNat_of_nonneg hp0.le).symm⟩
    have hS : 1 ≤ S := by exact_mod_cast hp0
    have heq : (q : ℝ) * Real.logb 2 3 - ((S : ℤ) : ℝ) =
        (q * Real.log 3 - S * Real.log 2) / Real.log 2 := by
      rw [Real.logb]; push_cast; field_simp
    rw [heq, abs_div, abs_of_pos hl2, le_div_iff₀ hl2]
    -- 2^S ≠ 3^q
    have hne : (2 : ℕ) ^ S ≠ 3 ^ q := by
      intro h
      have h2 : 2 ∣ 3 ^ q := by rw [← h]; exact dvd_pow_self 2 (by omega)
      have := (Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2)
      omega
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · -- 2^S < 3^q: T2
      have hT := theorem2_136 hq (S := S) (by exact_mod_cast hlt)
      rw [abs_of_pos (by
        have := Real.log_lt_log (by positivity) (show (2 : ℝ) ^ S < 3 ^ q by exact_mod_cast hlt)
        rw [Real.log_pow, Real.log_pow] at this; linarith)]
      set y : ℝ := (5600349 / 80 : ℝ) ^ ((68 : ℝ) / 5) with hy
      have hy0 : 0 < y := by positivity
      have hy5 : y ^ (5 : ℕ) = (5600349 / 80 : ℝ) ^ (68 : ℕ) := by
        rw [hy, ← Real.rpow_mul_natCast (by norm_num), ← Real.rpow_natCast]; norm_num
      have hyB : y ≤ 10 ^ 68 * 25 / (1098 * 0.6931471808) := by
        have h5 : y ^ (5 : ℕ) ≤ ((10 : ℝ) ^ 68 * 25 / (1098 * 0.6931471808)) ^ (5 : ℕ) := by
          rw [hy5]; norm_num
        exact (pow_le_pow_iff_left₀ hy0.le (by norm_num) (by norm_num)).mp h5
      have hc : (10 : ℝ) ^ (-68 : ℤ) * Real.log 2 ≤ 25 / 1098 / y := by
        rw [le_div_iff₀ hy0]
        have h1 : (10 : ℝ) ^ (-68 : ℤ) * Real.log 2 * y ≤ (10 : ℝ) ^ (-68 : ℤ) * 0.6931471808 *
            (10 ^ 68 * 25 / (1098 * 0.6931471808)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hl2'.le (by positivity)) hyB hy0.le
            (by positivity)
        have e : (10 : ℝ) ^ (-68 : ℤ) * 0.6931471808 * (10 ^ 68 * 25 / (1098 * 0.6931471808)) =
            25 / 1098 := by norm_num
        linarith
      calc (10 : ℝ) ^ (-68 : ℤ) / (q : ℝ) ^ ((68 : ℝ) / 5) * Real.log 2
          = (10 : ℝ) ^ (-68 : ℤ) * Real.log 2 / (q : ℝ) ^ ((68 : ℝ) / 5) := by ring
        _ ≤ (25 / 1098 / y) / (q : ℝ) ^ ((68 : ℝ) / 5) := div_le_div_of_nonneg_right hc hqpow.le
        _ ≤ _ := hT
    · -- 3^q < 2^S: T1 board form
      have hT := ErichouMeasure136.erichou136_T1 q S hq (by exact_mod_cast hgt)
      have hpos : 0 < (S : ℝ) * Real.log 2 - q * Real.log 3 := by
        have := Real.log_lt_log (by positivity) (show (3 : ℝ) ^ q < 2 ^ S by exact_mod_cast hgt)
        rw [Real.log_pow, Real.log_pow] at this; linarith
      rw [abs_of_neg (by linarith)]
      have heq2 : (S : ℝ) - q * Real.logb 2 3 = (S * Real.log 2 - q * Real.log 3) / Real.log 2 := by
        rw [Real.logb]; field_simp
      rw [heq2, le_div_iff₀ hl2] at hT
      have h53 : (10 : ℝ) ^ (-68 : ℤ) ≤ 10 ^ (-53 : ℤ) := by norm_num
      have : (10 : ℝ) ^ (-68 : ℤ) / (q : ℝ) ^ ((68 : ℝ) / 5) * Real.log 2 ≤
          (10 : ℝ) ^ (-53 : ℤ) / (q : ℝ) ^ ((68 : ℝ) / 5) * Real.log 2 := by
        apply mul_le_mul_of_nonneg_right _ hl2.le
        exact div_le_div_of_nonneg_right h53 hqpow.le
      linarith

end CollatzConjecture.ErichouMeasure136T2
