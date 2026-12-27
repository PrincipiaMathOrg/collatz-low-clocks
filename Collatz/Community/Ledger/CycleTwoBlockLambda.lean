import Mathlib
import Collatz.Community.Ledger.CycleTwoBlock
import Collatz.Community.Ledger.CycleBalancedBlock
import Collatz.Community.Ledger.CycleTwoBlockHigh

/-!
# `Λ < 9 e^{-k/12}` for closed two-block Collatz words (r = 2 of n-9915964eea)

Part lean-b12c1621c735, paper proof in n-2e480aa0a2. Setting of `CycleTwoBlock`: two blocks,
drops at least `2`, `y_i + 1 = 2 ^ (L_i + 1) * U_i` and `4 ≤ 2 ^ L_i * U_i` (i.e. `y_i + 1 ≥ 8`).
With `s = s0 + s1`, `k = k0 + k1`:

* `log_le_T`: `log (2^s / 3^k) ≤ T0 + T1`.
* `compensation_k`: if block 0 is high, `1458 * 32 ^ k < 4096 * 27 ^ k * 4 ^ L1`
  (the note's `k < 8.1595 L1 + 10.1595` in exact form, keeping the `t1` term).
* `high_case`: block 0 high gives `log (2^s/3^k) < 9 e^{-k/12}`.
* `balanced_case`: both blocks balanced, block 0 the longer, gives `< 3 e^{-k/12}`
  (the note states `3 e^{-k/11.47}`; the weaker `k/12` is what the final bound needs).
* `two_block_lambda_lt`: `log (2^s/3^k) < 9 e^{-k/12}` for every closed two-block word.

The only numerical inputs are `Real.exp_one_lt_d9` and `Real.log_two_gt_d9`.
-/

namespace CollatzConjecture.CycleTwoBlockLambda

open CycleBlockAffine CycleTwoBlock

/-- `x ≤ exp (a / m)` from `x ^ m ≤ exp a`. -/
theorem le_exp_div_of_pow_le {x a : ℝ} (m : ℕ) (hm : 0 < m) (hx : 0 ≤ x)
    (h : x ^ m ≤ Real.exp a) : x ≤ Real.exp (a / m) := by
  by_contra hc
  have hc' := not_le.mp hc
  have h1 := pow_lt_pow_left₀ hc' (Real.exp_pos _).le (Nat.pos_iff_ne_zero.mp hm)
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have e : Real.exp (a / m) ^ m = Real.exp a := by
    rw [← Real.exp_nat_mul]
    congr 1
    field_simp
  linarith

theorem exp_neg_one_gt : (256 / 729 : ℝ) < Real.exp (-1) := by
  have h1 : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; norm_num
  have he := Real.exp_one_lt_d9
  have hp := Real.exp_pos (-1)
  have hp1 := Real.exp_pos 1
  nlinarith

theorem twentyseven_pow_lt : (27 / 32 : ℝ) ^ 6 < Real.exp (-1) := by
  have e : (27 / 32 : ℝ) ^ 6 = 387420489 / 1073741824 := by norm_num
  rw [e]
  have h1 : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; norm_num
  have he := Real.exp_one_lt_d9
  have hp := Real.exp_pos (-1)
  have hp1 := Real.exp_pos 1
  nlinarith

theorem le_six_of_comp {K : ℕ} (h : (1458 : ℤ) * 32 ^ K < 4096 * 27 ^ K) : K ≤ 6 := by
  by_contra hc
  obtain ⟨m, rfl⟩ : ∃ m, K = 7 + m := ⟨K - 7, by omega⟩
  rw [pow_add, pow_add] at h
  have w : (27 : ℤ) ^ m ≤ 32 ^ m := pow_le_pow_left₀ (by norm_num) (by norm_num) m
  have hp : (0 : ℤ) < 27 ^ m := by positivity
  norm_num at h
  linarith

/-- `log (2 ^ s / 3 ^ k) ≤ T0 + T1`. -/
theorem log_le_T (L0 L1 : ℕ) (ds0 ds1 : List ℕ) (y0 y1 U0 U1 : ℤ)
    (hd0 : ∀ b ∈ ds0, 2 ≤ b) (hd1 : ∀ b ∈ ds1, 2 ≤ b)
    (hp0 : Path (List.replicate L0 1 ++ ds0) y0 y1)
    (hp1 : Path (List.replicate L1 1 ++ ds1) y1 y0)
    (hU0 : y0 + 1 = 2 ^ (L0 + 1) * U0) (hU1 : y1 + 1 = 2 ^ (L1 + 1) * U1)
    (h40 : 4 ≤ 2 ^ L0 * U0) (h41 : 4 ≤ 2 ^ L1 * U1) :
    Real.log ((2 : ℝ) ^ ((L0 + ds0.sum) + (L1 + ds1.sum)) /
      (3 : ℝ) ^ ((L0 + ds0.length) + (L1 + ds1.length))) ≤
      (F ds0 : ℝ) / (3 ^ (L0 + ds0.length) * (U0 : ℝ)) +
        (F ds1 : ℝ) / (3 ^ (L1 + ds1.length) * (U1 : ℝ)) := by
  have hd0' : ∀ b ∈ ds0, 1 ≤ b := fun b hb => by have := hd0 b hb; omega
  have hd1' : ∀ b ∈ ds1, 1 ≤ b := fun b hb => by have := hd1 b hb; omega
  have hU0p := CycleTwoBlockHigh.pos_of_four h40
  have hU1p := CycleTwoBlockHigh.pos_of_four h41
  have q0z := block_eq L0 L1 ds0 y0 y1 U0 U1 hd0' hp0 hU0 hU1
  have q1z := block_eq L1 L0 ds1 y1 y0 U1 U0 hd1' hp1 hU1 hU0
  have q0 : (3 : ℝ) ^ (L0 + ds0.length) * (U0 : ℝ) + (F ds0 : ℝ) =
      2 ^ (ds0.sum + L1) * (U1 : ℝ) := by
    have : ((2 ^ (ds0.sum + L1) * U1 - 3 ^ (L0 + ds0.length) * U0 : ℤ) : ℝ) = (F ds0 : ℝ) := by
      rw [q0z]
    push_cast at this
    linarith
  have q1 : (3 : ℝ) ^ (L1 + ds1.length) * (U1 : ℝ) + (F ds1 : ℝ) =
      2 ^ (ds1.sum + L0) * (U0 : ℝ) := by
    have : ((2 ^ (ds1.sum + L0) * U0 - 3 ^ (L1 + ds1.length) * U1 : ℤ) : ℝ) = (F ds1 : ℝ) := by
      rw [q1z]
    push_cast at this
    linarith
  have hU0r : (0 : ℝ) < U0 := by exact_mod_cast hU0p
  have hU1r : (0 : ℝ) < U1 := by exact_mod_cast hU1p
  have hX0 : (0 : ℝ) < 3 ^ (L0 + ds0.length) * (U0 : ℝ) := by positivity
  have hX1 : (0 : ℝ) < 3 ^ (L1 + ds1.length) * (U1 : ℝ) := by positivity
  have hF0 : (0 : ℝ) ≤ F ds0 := by exact_mod_cast F_nonneg ds0
  have hF1 : (0 : ℝ) ≤ F ds1 := by exact_mod_cast F_nonneg ds1
  have e0 : 1 + (F ds0 : ℝ) / (3 ^ (L0 + ds0.length) * (U0 : ℝ)) =
      2 ^ (ds0.sum + L1) * (U1 : ℝ) / (3 ^ (L0 + ds0.length) * (U0 : ℝ)) := by
    rw [← q0, add_div, div_self hX0.ne']
  have e1 : 1 + (F ds1 : ℝ) / (3 ^ (L1 + ds1.length) * (U1 : ℝ)) =
      2 ^ (ds1.sum + L0) * (U0 : ℝ) / (3 ^ (L1 + ds1.length) * (U1 : ℝ)) := by
    rw [← q1, add_div, div_self hX1.ne']
  have hprod : (2 : ℝ) ^ ((L0 + ds0.sum) + (L1 + ds1.sum)) /
      (3 : ℝ) ^ ((L0 + ds0.length) + (L1 + ds1.length)) =
      (1 + (F ds0 : ℝ) / (3 ^ (L0 + ds0.length) * (U0 : ℝ))) *
        (1 + (F ds1 : ℝ) / (3 ^ (L1 + ds1.length) * (U1 : ℝ))) := by
    rw [e0, e1, div_mul_div_comm, div_eq_div_iff (by positivity) (by positivity)]
    ring
  have hT0n : 0 ≤ (F ds0 : ℝ) / (3 ^ (L0 + ds0.length) * (U0 : ℝ)) := div_nonneg hF0 hX0.le
  have hT1n : 0 ≤ (F ds1 : ℝ) / (3 ^ (L1 + ds1.length) * (U1 : ℝ)) := div_nonneg hF1 hX1.le
  rw [hprod, Real.log_mul (ne_of_gt (by linarith)) (ne_of_gt (by linarith))]
  have l0 := Real.log_le_sub_one_of_pos
    (show (0 : ℝ) < 1 + (F ds0 : ℝ) / (3 ^ (L0 + ds0.length) * (U0 : ℝ)) by linarith)
  have l1 := Real.log_le_sub_one_of_pos
    (show (0 : ℝ) < 1 + (F ds1 : ℝ) / (3 ^ (L1 + ds1.length) * (U1 : ℝ)) by linarith)
  linarith

/-- `log (2 ^ s / 3 ^ k) < 7 / 9`, from `9 * 2 ^ s < 16 * 3 ^ k`. -/
theorem log_lt_seven_ninths (L0 L1 : ℕ) (ds0 ds1 : List ℕ) (y0 y1 U0 U1 : ℤ)
    (hd0 : ∀ b ∈ ds0, 2 ≤ b) (hd1 : ∀ b ∈ ds1, 2 ≤ b)
    (hp0 : Path (List.replicate L0 1 ++ ds0) y0 y1)
    (hp1 : Path (List.replicate L1 1 ++ ds1) y1 y0)
    (hU0 : y0 + 1 = 2 ^ (L0 + 1) * U0) (hU1 : y1 + 1 = 2 ^ (L1 + 1) * U1)
    (h40 : 4 ≤ 2 ^ L0 * U0) (h41 : 4 ≤ 2 ^ L1 * U1) :
    Real.log ((2 : ℝ) ^ ((L0 + ds0.sum) + (L1 + ds1.sum)) /
      (3 : ℝ) ^ ((L0 + ds0.length) + (L1 + ds1.length))) < 7 / 9 := by
  have hn := nine_pow_lt L0 L1 ds0 ds1 y0 y1 U0 U1 hd0 hd1 hp0 hp1 hU0 hU1 h40 h41
  have hn' : (9 : ℝ) * 2 ^ ((L0 + ds0.sum) + (L1 + ds1.sum)) <
      16 * 3 ^ ((L0 + ds0.length) + (L1 + ds1.length)) := by exact_mod_cast hn
  have h3 : (0 : ℝ) < 3 ^ ((L0 + ds0.length) + (L1 + ds1.length)) := by positivity
  have hq : (2 : ℝ) ^ ((L0 + ds0.sum) + (L1 + ds1.sum)) /
      3 ^ ((L0 + ds0.length) + (L1 + ds1.length)) < 16 / 9 := by
    rw [div_lt_iff₀ h3]; linarith
  have hpos : (0 : ℝ) < (2 : ℝ) ^ ((L0 + ds0.sum) + (L1 + ds1.sum)) /
      3 ^ ((L0 + ds0.length) + (L1 + ds1.length)) := by positivity
  have := Real.log_le_sub_one_of_pos hpos
  linarith

/-- Small `k` (at most `10`): the bound follows from `Λ < 7/9`. -/
theorem small_k (L0 L1 : ℕ) (ds0 ds1 : List ℕ) (y0 y1 U0 U1 : ℤ)
    (hd0 : ∀ b ∈ ds0, 2 ≤ b) (hd1 : ∀ b ∈ ds1, 2 ≤ b)
    (hp0 : Path (List.replicate L0 1 ++ ds0) y0 y1)
    (hp1 : Path (List.replicate L1 1 ++ ds1) y1 y0)
    (hU0 : y0 + 1 = 2 ^ (L0 + 1) * U0) (hU1 : y1 + 1 = 2 ^ (L1 + 1) * U1)
    (h40 : 4 ≤ 2 ^ L0 * U0) (h41 : 4 ≤ 2 ^ L1 * U1)
    (hK : (L0 + ds0.length) + (L1 + ds1.length) ≤ 10) :
    Real.log ((2 : ℝ) ^ ((L0 + ds0.sum) + (L1 + ds1.sum)) /
      (3 : ℝ) ^ ((L0 + ds0.length) + (L1 + ds1.length))) <
      9 * Real.exp (-(((L0 + ds0.length) + (L1 + ds1.length) : ℕ) : ℝ) / 12) := by
  have h1 := log_lt_seven_ninths L0 L1 ds0 ds1 y0 y1 U0 U1 hd0 hd1 hp0 hp1 hU0 hU1 h40 h41
  have h2 := Real.add_one_le_exp (-(((L0 + ds0.length) + (L1 + ds1.length) : ℕ) : ℝ) / 12)
  have hK' : (((L0 + ds0.length) + (L1 + ds1.length) : ℕ) : ℝ) ≤ 10 := by exact_mod_cast hK
  linarith

/-- High block 0, exact form keeping `t1`: `1458 * 32 ^ k < 4096 * 27 ^ k * 4 ^ L1`. -/
theorem compensation_k (L0 L1 : ℕ) (ds0 ds1 : List ℕ) (y0 y1 U0 U1 : ℤ)
    (hd0 : ∀ b ∈ ds0, 2 ≤ b) (hd1 : ∀ b ∈ ds1, 2 ≤ b)
    (hp0 : Path (List.replicate L0 1 ++ ds0) y0 y1)
    (hp1 : Path (List.replicate L1 1 ++ ds1) y1 y0)
    (hU0 : y0 + 1 = 2 ^ (L0 + 1) * U0) (hU1 : y1 + 1 = 2 ^ (L1 + 1) * U1)
    (h40 : 4 ≤ 2 ^ L0 * U0) (h41 : 4 ≤ 2 ^ L1 * U1)
    (high : 5 * (L0 + ds0.length) < 3 * (L0 + ds0.sum)) :
    (1458 : ℤ) * 32 ^ ((L0 + ds0.length) + (L1 + ds1.length)) <
      4096 * 27 ^ ((L0 + ds0.length) + (L1 + ds1.length)) * 4 ^ L1 := by
  have hn := nine_pow_lt L0 L1 ds0 ds1 y0 y1 U0 U1 hd0 hd1 hp0 hp1 hU0 hU1 h40 h41
  have es : (2 : ℤ) ^ ((L0 + ds0.sum) + (L1 + ds1.sum)) =
      2 ^ (L0 + ds0.sum) * 2 ^ (L1 + ds1.sum) := pow_add _ _ _
  have ek : (3 : ℤ) ^ ((L0 + ds0.length) + (L1 + ds1.length)) =
      3 ^ (L0 + ds0.length) * 3 ^ (L1 + ds1.length) := pow_add _ _ _
  rw [es, ek] at hn
  have hc := CycleTwoBlockHigh.cube_lt hn (by positivity)
  have hB1 := CycleBalancedBlock.two_length_le_sum ds1 hd1
  have a0 : (2 : ℤ) * 32 ^ (L0 + ds0.length) ≤ (2 ^ (L0 + ds0.sum)) ^ 3 := by
    have h1 : (2 : ℤ) ^ (5 * (L0 + ds0.length) + 1) ≤ 2 ^ (3 * (L0 + ds0.sum)) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have e1 : (2 : ℤ) ^ (5 * (L0 + ds0.length) + 1) = 2 * 32 ^ (L0 + ds0.length) := by
      rw [pow_succ, pow_mul]
      ring
    have e2 : ((2 : ℤ) ^ (L0 + ds0.sum)) ^ 3 = 2 ^ (3 * (L0 + ds0.sum)) := by
      rw [← pow_mul, mul_comm]
    rw [e2, ← e1]
    exact h1
  have a1 : (8 : ℤ) ^ L1 * 64 ^ ds1.length ≤ (2 ^ (L1 + ds1.sum)) ^ 3 := by
    have h1 : (2 : ℤ) ^ (3 * L1 + 6 * ds1.length) ≤ 2 ^ (3 * (L1 + ds1.sum)) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have e1 : (2 : ℤ) ^ (3 * L1 + 6 * ds1.length) = 8 ^ L1 * 64 ^ ds1.length := by
      rw [pow_add, pow_mul, pow_mul]
      norm_num
    have e2 : ((2 : ℤ) ^ (L1 + ds1.sum)) ^ 3 = 2 ^ (3 * (L1 + ds1.sum)) := by
      rw [← pow_mul, mul_comm]
    rw [e2, ← e1]
    exact h1
  have c0 : ((3 : ℤ) ^ (L0 + ds0.length)) ^ 3 = 27 ^ (L0 + ds0.length) := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have c1 : ((3 : ℤ) ^ (L1 + ds1.length)) ^ 3 = 27 ^ L1 * 27 ^ ds1.length := by
    rw [← pow_mul, show (L1 + ds1.length) * 3 = 3 * L1 + 3 * ds1.length by ring, pow_add,
      pow_mul, pow_mul]
    norm_num
  have hc' : 729 * ((2 : ℤ) ^ (L0 + ds0.sum)) ^ 3 * ((2 : ℤ) ^ (L1 + ds1.sum)) ^ 3 <
      4096 * (27 ^ (L0 + ds0.length) * (27 ^ L1 * 27 ^ ds1.length)) := by
    rw [← c0, ← c1]
    calc 729 * ((2 : ℤ) ^ (L0 + ds0.sum)) ^ 3 * ((2 : ℤ) ^ (L1 + ds1.sum)) ^ 3
        = (9 * (2 ^ (L0 + ds0.sum) * 2 ^ (L1 + ds1.sum))) ^ 3 := by ring
      _ < (16 * (3 ^ (L0 + ds0.length) * 3 ^ (L1 + ds1.length))) ^ 3 := hc
      _ = 4096 * (((3 : ℤ) ^ (L0 + ds0.length)) ^ 3 * ((3 : ℤ) ^ (L1 + ds1.length)) ^ 3) := by
        ring
  have p1 : (2 : ℤ) * 32 ^ (L0 + ds0.length) * (8 ^ L1 * 64 ^ ds1.length) ≤
      ((2 : ℤ) ^ (L0 + ds0.sum)) ^ 3 * ((2 : ℤ) ^ (L1 + ds1.sum)) ^ 3 :=
    mul_le_mul a0 a1 (by positivity) (by positivity)
  have key : (1458 : ℤ) * 32 ^ (L0 + ds0.length) * (8 ^ L1 * 64 ^ ds1.length) <
      4096 * (27 ^ (L0 + ds0.length) * (27 ^ L1 * 27 ^ ds1.length)) := by
    nlinarith [p1, hc']
  have g1 : (32 : ℤ) ^ ((L0 + ds0.length) + (L1 + ds1.length)) =
      32 ^ (L0 + ds0.length) * (8 ^ L1 * 4 ^ L1) * 32 ^ ds1.length := by
    rw [pow_add (32 : ℤ) (L0 + ds0.length) (L1 + ds1.length), pow_add (32 : ℤ) L1 ds1.length,
      show (32 : ℤ) ^ L1 = 8 ^ L1 * 4 ^ L1 by rw [← mul_pow]; norm_num]
    ring
  have g2 : (27 : ℤ) ^ ((L0 + ds0.length) + (L1 + ds1.length)) =
      27 ^ (L0 + ds0.length) * (27 ^ L1 * 27 ^ ds1.length) := by
    rw [pow_add (27 : ℤ) (L0 + ds0.length) (L1 + ds1.length), pow_add (27 : ℤ) L1 ds1.length]
  have w2 : (32 : ℤ) ^ ds1.length ≤ 64 ^ ds1.length :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have k2 := mul_lt_mul_of_pos_right key (show (0 : ℤ) < 4 ^ L1 by positivity)
  have k3 : (32 : ℤ) ^ (L0 + ds0.length) * (8 ^ L1 * 4 ^ L1) * 32 ^ ds1.length ≤
      32 ^ (L0 + ds0.length) * (8 ^ L1 * 4 ^ L1) * 64 ^ ds1.length :=
    mul_le_mul_of_nonneg_left w2 (by positivity)
  rw [g1, g2]
  nlinarith [k2, k3]

/-- **High block 0**: `log (2 ^ s / 3 ^ k) < 9 e^{-k/12}`. -/
theorem high_case (L0 L1 : ℕ) (ds0 ds1 : List ℕ) (y0 y1 U0 U1 : ℤ)
    (hd0 : ∀ b ∈ ds0, 2 ≤ b) (hd1 : ∀ b ∈ ds1, 2 ≤ b)
    (hp0 : Path (List.replicate L0 1 ++ ds0) y0 y1)
    (hp1 : Path (List.replicate L1 1 ++ ds1) y1 y0)
    (hU0 : y0 + 1 = 2 ^ (L0 + 1) * U0) (hU1 : y1 + 1 = 2 ^ (L1 + 1) * U1)
    (h40 : 4 ≤ 2 ^ L0 * U0) (h41 : 4 ≤ 2 ^ L1 * U1)
    (high : 5 * (L0 + ds0.length) < 3 * (L0 + ds0.sum)) :
    Real.log ((2 : ℝ) ^ ((L0 + ds0.sum) + (L1 + ds1.sum)) /
      (3 : ℝ) ^ ((L0 + ds0.length) + (L1 + ds1.length))) <
      9 * Real.exp (-(((L0 + ds0.length) + (L1 + ds1.length) : ℕ) : ℝ) / 12) := by
  have hcomp := compensation_k L0 L1 ds0 ds1 y0 y1 U0 U1 hd0 hd1 hp0 hp1 hU0 hU1 h40 h41 high
  rcases Nat.eq_zero_or_pos L1 with h0 | hL1
  · have hc2 : (1458 : ℤ) * 32 ^ ((L0 + ds0.length) + (L1 + ds1.length)) <
        4096 * 27 ^ ((L0 + ds0.length) + (L1 + ds1.length)) := by
      have h := hcomp
      rw [h0, pow_zero, mul_one] at h
      rw [h0]
      exact h
    have h6 := le_six_of_comp hc2
    exact small_k L0 L1 ds0 ds1 y0 y1 U0 U1 hd0 hd1 hp0 hp1 hU0 hU1 h40 h41 (by omega)
  · have hlam := CycleTwoBlockHigh.high_lambda L0 L1 ds0 ds1 y0 y1 U0 U1 hd0 hd1 hp0 hp1
      hU0 hU1 h40 h41 high hL1
    have hP : (0 : ℝ) < 2 ^ L1 := by positivity
    have hcompR : (1458 : ℝ) * 32 ^ ((L0 + ds0.length) + (L1 + ds1.length)) <
        4096 * 27 ^ ((L0 + ds0.length) + (L1 + ds1.length)) * 4 ^ L1 := by
      exact_mod_cast hcomp
    have e4 : (4 : ℝ) ^ L1 = (2 ^ L1) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    rw [e4] at hcompR
    have hxQ : (27 / 32 : ℝ) ^ ((L0 + ds0.length) + (L1 + ds1.length)) *
        32 ^ ((L0 + ds0.length) + (L1 + ds1.length)) =
        27 ^ ((L0 + ds0.length) + (L1 + ds1.length)) := by
      rw [← mul_pow]
      norm_num
    have hQ : (0 : ℝ) < 32 ^ ((L0 + ds0.length) + (L1 + ds1.length)) := by positivity
    have hx6 : ((27 / 32 : ℝ) ^ ((L0 + ds0.length) + (L1 + ds1.length))) ^ 6 ≤
        Real.exp (-(((L0 + ds0.length) + (L1 + ds1.length) : ℕ) : ℝ)) := by
      have m : ((27 / 32 : ℝ) ^ 6) ^ ((L0 + ds0.length) + (L1 + ds1.length)) ≤
          Real.exp (-1) ^ ((L0 + ds0.length) + (L1 + ds1.length)) :=
        pow_le_pow_left₀ (by positivity) twentyseven_pow_lt.le _
      have e1 : ((27 / 32 : ℝ) ^ ((L0 + ds0.length) + (L1 + ds1.length))) ^ 6 =
          ((27 / 32 : ℝ) ^ 6) ^ ((L0 + ds0.length) + (L1 + ds1.length)) := by
        rw [← pow_mul, ← pow_mul, mul_comm]
      have e2 : Real.exp (-1) ^ ((L0 + ds0.length) + (L1 + ds1.length)) =
          Real.exp (-(((L0 + ds0.length) + (L1 + ds1.length) : ℕ) : ℝ)) := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring
      rw [e1, ← e2]
      exact m
    have hxE' := le_exp_div_of_pow_le 6 (by norm_num) (by positivity) hx6
    have eE : Real.exp (-(((L0 + ds0.length) + (L1 + ds1.length) : ℕ) : ℝ) / 12) ^ 2 =
        Real.exp (-(((L0 + ds0.length) + (L1 + ds1.length) : ℕ) : ℝ) / ((6 : ℕ) : ℝ)) := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    have hxE : (27 / 32 : ℝ) ^ ((L0 + ds0.length) + (L1 + ds1.length)) ≤
        Real.exp (-(((L0 + ds0.length) + (L1 + ds1.length) : ℕ) : ℝ) / 12) ^ 2 := by
      rw [eE]
      exact hxE'
    have hEpos := Real.exp_pos (-(((L0 + ds0.length) + (L1 + ds1.length) : ℕ) : ℝ) / 12)
    generalize Real.log ((2 : ℝ) ^ ((L0 + ds0.sum) + (L1 + ds1.sum)) /
      (3 : ℝ) ^ ((L0 + ds0.length) + (L1 + ds1.length))) = Λ at hlam ⊢
    generalize Real.exp (-(((L0 + ds0.length) + (L1 + ds1.length) : ℕ) : ℝ) / 12) = E
      at hxE hEpos ⊢
    generalize (27 / 32 : ℝ) ^ ((L0 + ds0.length) + (L1 + ds1.length)) = x at hxQ hxE
    generalize (32 : ℝ) ^ ((L0 + ds0.length) + (L1 + ds1.length)) = Q at hxQ hQ hcompR
    generalize (27 : ℝ) ^ ((L0 + ds0.length) + (L1 + ds1.length)) = R at hxQ hcompR
    generalize (2 : ℝ) ^ L1 = P at hlam hP hcompR
    by_contra hge
    have hge' : 9 * E ≤ Λ := not_lt.mp hge
    have h1 : Λ * P < 34 / 9 := by rwa [lt_div_iff₀ hP] at hlam
    have hΛ0 : 0 ≤ Λ := by linarith
    have h2 : (Λ * P) ^ 2 < (34 / 9) ^ 2 :=
      pow_lt_pow_left₀ h1 (mul_nonneg hΛ0 hP.le) (by norm_num)
    have h3 : 81 * E ^ 2 ≤ Λ ^ 2 := by
      calc 81 * E ^ 2 = (9 * E) ^ 2 := by ring
        _ ≤ Λ ^ 2 := pow_le_pow_left₀ (by linarith) hge' 2
    have m1 : 81 * E ^ 2 * P ^ 2 ≤ Λ ^ 2 * P ^ 2 := mul_le_mul_of_nonneg_right h3 (sq_nonneg P)
    have m2 : Λ ^ 2 * P ^ 2 < (34 / 9) ^ 2 := by
      have e : (Λ * P) ^ 2 = Λ ^ 2 * P ^ 2 := by ring
      rw [← e]
      exact h2
    have m3 : R ≤ E ^ 2 * Q := by
      rw [← hxQ]
      exact mul_le_mul_of_nonneg_right hxE hQ.le
    have m5 : 1458 < 4096 * (E ^ 2 * P ^ 2) := by
      by_contra hc
      have hc' := not_lt.mp hc
      have m6 := mul_le_mul_of_nonneg_right hc' hQ.le
      have m4 : R * P ^ 2 ≤ E ^ 2 * Q * P ^ 2 := mul_le_mul_of_nonneg_right m3 (sq_nonneg P)
      nlinarith [m6, m4, hcompR]
    nlinarith [m1, m2, m5]

/-- **Both blocks balanced**, block 0 the longer: `log (2 ^ s / 3 ^ k) < 3 e^{-k/12}`. -/
theorem balanced_case (L0 L1 : ℕ) (ds0 ds1 : List ℕ) (y0 y1 U0 U1 : ℤ)
    (hd0 : ∀ b ∈ ds0, 2 ≤ b) (hd1 : ∀ b ∈ ds1, 2 ≤ b)
    (hp0 : Path (List.replicate L0 1 ++ ds0) y0 y1)
    (hp1 : Path (List.replicate L1 1 ++ ds1) y1 y0)
    (hU0 : y0 + 1 = 2 ^ (L0 + 1) * U0) (hU1 : y1 + 1 = 2 ^ (L1 + 1) * U1)
    (h40 : 4 ≤ 2 ^ L0 * U0) (h41 : 4 ≤ 2 ^ L1 * U1)
    (bal0 : 3 * (L0 + ds0.sum) ≤ 5 * (L0 + ds0.length))
    (bal1 : 3 * (L1 + ds1.sum) ≤ 5 * (L1 + ds1.length))
    (hle : L1 + ds1.length ≤ L0 + ds0.length) :
    Real.log ((2 : ℝ) ^ ((L0 + ds0.sum) + (L1 + ds1.sum)) /
      (3 : ℝ) ^ ((L0 + ds0.length) + (L1 + ds1.length))) <
      3 * Real.exp (-(((L0 + ds0.length) + (L1 + ds1.length) : ℕ) : ℝ) / 12) := by
  have ht0 := CycleBalancedBlock.length_le_two_mul L0 ds0 hd0 bal0
  rcases Nat.eq_zero_or_pos L0 with hL0 | hL0
  · have hs : (L0 + ds0.sum) + (L1 + ds1.sum) = 0 := by omega
    have hk : (L0 + ds0.length) + (L1 + ds1.length) = 0 := by omega
    rw [hs, hk]
    norm_num
  have hU0p := CycleTwoBlockHigh.pos_of_four h40
  have hU1p := CycleTwoBlockHigh.pos_of_four h41
  have h1U0 : (1 : ℤ) ≤ U0 := by omega
  have hlog := log_le_T L0 L1 ds0 ds1 y0 y1 U0 U1 hd0 hd1 hp0 hp1 hU0 hU1 h40 h41
  have hU0r : (0 : ℝ) < U0 := by exact_mod_cast hU0p
  have hU1r : (0 : ℝ) < U1 := by exact_mod_cast hU1p
  have hF0 : (0 : ℝ) ≤ F ds0 := by exact_mod_cast F_nonneg ds0
  have hF1 : (0 : ℝ) ≤ F ds1 := by exact_mod_cast F_nonneg ds1
  have hX0 : (0 : ℝ) < 3 ^ (L0 + ds0.length) * (U0 : ℝ) := by positivity
  have hX1 : (0 : ℝ) < 3 ^ (L1 + ds1.length) * (U1 : ℝ) := by positivity
  have hT0n : 0 ≤ (F ds0 : ℝ) / (3 ^ (L0 + ds0.length) * (U0 : ℝ)) := div_nonneg hF0 hX0.le
  have hT1n : 0 ≤ (F ds1 : ℝ) / (3 ^ (L1 + ds1.length) * (U1 : ℝ)) := div_nonneg hF1 hX1.le
  -- block 0: the balanced cube bound
  have hcube := CycleBalancedBlock.balanced_cube_lt L0 ds0 hd0 (U := (U0 : ℚ))
    (by exact_mod_cast h1U0) bal0
  have hcubeR : ((F ds0 : ℝ) / ((U0 : ℝ) * 3 ^ (L0 + ds0.length))) ^ 3 <
      (16 / 27 : ℝ) ^ (L0 + ds0.length) := by
    have h : ((((F ds0 : ℚ) / ((U0 : ℚ) * 3 ^ (L0 + ds0.length))) ^ 3 : ℚ) : ℝ) <
        (((16 / 27 : ℚ) ^ (L0 + ds0.length) : ℚ) : ℝ) := Rat.cast_lt.mpr hcube
    push_cast at h
    linarith
  rw [mul_comm (U0 : ℝ)] at hcubeR
  have hT0six : ((F ds0 : ℝ) / (3 ^ (L0 + ds0.length) * (U0 : ℝ))) ^ 6 ≤
      Real.exp (-(((L0 + ds0.length) + (L1 + ds1.length) : ℕ) : ℝ) / 2) := by
    have sq := pow_lt_pow_left₀ hcubeR (pow_nonneg hT0n 3) two_ne_zero
    have e1 : (((F ds0 : ℝ) / (3 ^ (L0 + ds0.length) * (U0 : ℝ))) ^ 3) ^ 2 =
        ((F ds0 : ℝ) / (3 ^ (L0 + ds0.length) * (U0 : ℝ))) ^ 6 := by ring
    have e2 : ((16 / 27 : ℝ) ^ (L0 + ds0.length)) ^ 2 = (256 / 729 : ℝ) ^ (L0 + ds0.length) := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    have m1 : (256 / 729 : ℝ) ^ (L0 + ds0.length) ≤ Real.exp (-1) ^ (L0 + ds0.length) :=
      pow_le_pow_left₀ (by norm_num) exp_neg_one_gt.le _
    have e3 : Real.exp (-1) ^ (L0 + ds0.length) =
        Real.exp (((L0 + ds0.length : ℕ) : ℝ) * (-1)) := (Real.exp_nat_mul _ _).symm
    have m2 : Real.exp (((L0 + ds0.length : ℕ) : ℝ) * (-1)) ≤
        Real.exp (-(((L0 + ds0.length) + (L1 + ds1.length) : ℕ) : ℝ) / 2) := by
      apply Real.exp_le_exp.mpr
      have h : (((L0 + ds0.length) + (L1 + ds1.length) : ℕ) : ℝ) ≤
          2 * ((L0 + ds0.length : ℕ) : ℝ) := by
        exact_mod_cast (show (L0 + ds0.length) + (L1 + ds1.length) ≤ 2 * (L0 + ds0.length) by
          omega)
      linarith
    rw [e1, e2] at sq
    linarith [sq, m1, e3, m2]
  have hT0E := le_exp_div_of_pow_le 6 (by norm_num) hT0n hT0six
  have eE : (-(((L0 + ds0.length) + (L1 + ds1.length) : ℕ) : ℝ) / 2) / ((6 : ℕ) : ℝ) =
      -(((L0 + ds0.length) + (L1 + ds1.length) : ℕ) : ℝ) / 12 := by
    push_cast
    ring
  rw [eE] at hT0E
  -- block 1: `T1 < 2 ^ (1 - L0)` and `6 * L0 ≥ k`
  have hb := pow_mul_F_lt L1 L0 ds1 y1 y0 U1 U0 hd1 hp1 hU1 hU0 hL0 h1U0
  have hbR : (2 : ℝ) ^ L0 * (F ds1 : ℝ) < 2 * 3 ^ (L1 + ds1.length) * (U1 : ℝ) := by
    exact_mod_cast hb
  have hT1P : (F ds1 : ℝ) / (3 ^ (L1 + ds1.length) * (U1 : ℝ)) * 2 ^ L0 < 2 := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hX1]
    linarith
  have h6 : (L0 + ds0.length) + (L1 + ds1.length) ≤ 6 * L0 := by omega
  have h6r : (((L0 + ds0.length) + (L1 + ds1.length) : ℕ) : ℝ) ≤ 6 * (L0 : ℝ) := by
    exact_mod_cast h6
  have hl2 := Real.log_two_gt_d9
  have hL0r : (0 : ℝ) ≤ L0 := Nat.cast_nonneg _
  have e2 : (2 : ℝ) ^ L0 = Real.exp ((L0 : ℝ) * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  have hexp : Real.exp ((((L0 + ds0.length) + (L1 + ds1.length) : ℕ) : ℝ) / 12) ≤ 2 ^ L0 := by
    rw [e2]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left hl2.le hL0r]
  have hEE : Real.exp ((((L0 + ds0.length) + (L1 + ds1.length) : ℕ) : ℝ) / 12) *
      Real.exp (-(((L0 + ds0.length) + (L1 + ds1.length) : ℕ) : ℝ) / 12) = 1 := by
    rw [← Real.exp_add, show (((L0 + ds0.length) + (L1 + ds1.length) : ℕ) : ℝ) / 12 +
      -(((L0 + ds0.length) + (L1 + ds1.length) : ℕ) : ℝ) / 12 = 0 by ring, Real.exp_zero]
  have a1 : (F ds1 : ℝ) / (3 ^ (L1 + ds1.length) * (U1 : ℝ)) *
      Real.exp ((((L0 + ds0.length) + (L1 + ds1.length) : ℕ) : ℝ) / 12) < 2 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hexp hT1n) hT1P
  have a2 := mul_lt_mul_of_pos_right a1
    (Real.exp_pos (-(((L0 + ds0.length) + (L1 + ds1.length) : ℕ) : ℝ) / 12))
  have a3 : (F ds1 : ℝ) / (3 ^ (L1 + ds1.length) * (U1 : ℝ)) *
      Real.exp ((((L0 + ds0.length) + (L1 + ds1.length) : ℕ) : ℝ) / 12) *
      Real.exp (-(((L0 + ds0.length) + (L1 + ds1.length) : ℕ) : ℝ) / 12) =
      (F ds1 : ℝ) / (3 ^ (L1 + ds1.length) * (U1 : ℝ)) := by
    rw [mul_assoc, hEE, mul_one]
  linarith [hlog, hT0E, a2, a3]

/-- **`Λ < 9 e^{-k/12}` for every closed two-block word** with drops at least `2` and
both block minima `y_i + 1 ≥ 8`. -/
theorem two_block_lambda_lt (L0 L1 : ℕ) (ds0 ds1 : List ℕ) (y0 y1 U0 U1 : ℤ)
    (hd0 : ∀ b ∈ ds0, 2 ≤ b) (hd1 : ∀ b ∈ ds1, 2 ≤ b)
    (hp0 : Path (List.replicate L0 1 ++ ds0) y0 y1)
    (hp1 : Path (List.replicate L1 1 ++ ds1) y1 y0)
    (hU0 : y0 + 1 = 2 ^ (L0 + 1) * U0) (hU1 : y1 + 1 = 2 ^ (L1 + 1) * U1)
    (h40 : 4 ≤ 2 ^ L0 * U0) (h41 : 4 ≤ 2 ^ L1 * U1) :
    Real.log ((2 : ℝ) ^ ((L0 + ds0.sum) + (L1 + ds1.sum)) /
      (3 : ℝ) ^ ((L0 + ds0.length) + (L1 + ds1.length))) <
      9 * Real.exp (-(((L0 + ds0.length) + (L1 + ds1.length) : ℕ) : ℝ) / 12) := by
  have hE := Real.exp_pos (-(((L0 + ds0.length) + (L1 + ds1.length) : ℕ) : ℝ) / 12)
  by_cases high0 : 5 * (L0 + ds0.length) < 3 * (L0 + ds0.sum)
  · exact high_case L0 L1 ds0 ds1 y0 y1 U0 U1 hd0 hd1 hp0 hp1 hU0 hU1 h40 h41 high0
  by_cases high1 : 5 * (L1 + ds1.length) < 3 * (L1 + ds1.sum)
  · have h := high_case L1 L0 ds1 ds0 y1 y0 U1 U0 hd1 hd0 hp1 hp0 hU1 hU0 h41 h40 high1
    rw [add_comm (L1 + ds1.sum), add_comm (L1 + ds1.length)] at h
    exact h
  have bal0 : 3 * (L0 + ds0.sum) ≤ 5 * (L0 + ds0.length) := by omega
  have bal1 : 3 * (L1 + ds1.sum) ≤ 5 * (L1 + ds1.length) := by omega
  rcases le_total (L1 + ds1.length) (L0 + ds0.length) with hle | hle
  · have h := balanced_case L0 L1 ds0 ds1 y0 y1 U0 U1 hd0 hd1 hp0 hp1 hU0 hU1 h40 h41
      bal0 bal1 hle
    linarith
  · have h := balanced_case L1 L0 ds1 ds0 y1 y0 U1 U0 hd1 hd0 hp1 hp0 hU1 hU0 h41 h40
      bal1 bal0 hle
    rw [add_comm (L1 + ds1.sum), add_comm (L1 + ds1.length)] at h
    linarith

#print axioms log_le_T
#print axioms compensation_k
#print axioms high_case
#print axioms balanced_case
#print axioms two_block_lambda_lt

end CollatzConjecture.CycleTwoBlockLambda
