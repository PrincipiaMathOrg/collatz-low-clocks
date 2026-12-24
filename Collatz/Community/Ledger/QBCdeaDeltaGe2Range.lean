import Mathlib
import Collatz.Community.Ledger.QBCdeaMaxOverS

/-!
[lean-h] Stage 3 range lemmas (draft, do-not-submit) of
lean-8c44aa9dde76: prod XUVY factorization and the box range
derivations of paper n-e0caf66a60 (iii).  Abstract only.
-/

namespace CollatzConjecture.QBCdeaDeltaGe2Range

/-- X*U*V*Y factorization when d = a + t:
    = ((3/4)^s / 2^delta) * ((3/4)^a * (3/2)^t). -/
theorem prod_factor {a s t delta : ℕ} :
    (1 / 2 : ℝ) ^ a * (3 / 2) ^ (a + t) * (3 / 2) ^ s
        * (1 / 2) ^ (s + delta)
      = ((3 / 4) ^ s / 2 ^ delta) * ((3 / 4) ^ a * (3 / 2) ^ t) := by
  rw [pow_add, pow_add]
  field_simp
  have ea : (1 / 2 : ℝ) ^ a * (3 / 2) ^ a = (3 / 4) ^ a := by
    rw [← mul_pow]; norm_num
  have es : (3 / 2 : ℝ) ^ s * (1 / 2) ^ s = (3 / 4) ^ s := by
    rw [← mul_pow]; norm_num
  have ed : (1 / 2 : ℝ) ^ delta * 2 ^ delta = 1 := by
    rw [← mul_pow]; norm_num
  calc (1 / 2 : ℝ) ^ a * (3 / 2) ^ a * (3 / 2) ^ s * (1 / 2) ^ s
        * (1 / 2) ^ delta * 2 ^ delta
      = ((1 / 2) ^ a * (3 / 2) ^ a) * ((3 / 2) ^ s * (1 / 2) ^ s)
        * ((1 / 2) ^ delta * 2 ^ delta) := by ring
    _ = (3 / 4) ^ s * (3 / 4) ^ a := by rw [ea, es, ed]; ring

/-- VY factor bound: (3/4)^s / 2^delta <= 1/4 for delta >= 2. -/
theorem vy_le_quarter {s delta : ℕ} (hdelta : 2 ≤ delta) :
    (3 / 4 : ℝ) ^ s / 2 ^ delta ≤ 1 / 4 := by
  have h1 : (3 / 4 : ℝ) ^ s ≤ 1 := by
    apply pow_le_one₀ <;> norm_num
  have h2 : (4 : ℝ) ≤ 2 ^ delta := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ delta := by
          apply pow_le_pow_right₀ (by norm_num) hdelta
  rw [div_le_iff₀ (by positivity : (0:ℝ) < 2 ^ delta)]
  nlinarith [h1, h2]

/-- delta <= 3 in the box: if delta >= 4 then
    (3/4)^s / 2^delta <= 1/16 < 512/6561. -/
theorem vy_lt_of_delta_ge_four {s delta : ℕ} (hdelta : 4 ≤ delta) :
    (3 / 4 : ℝ) ^ s / 2 ^ delta < 512 / 6561 := by
  have h1 : (3 / 4 : ℝ) ^ s ≤ 1 := by
    apply pow_le_one₀ <;> norm_num
  have h2 : (16 : ℝ) ≤ 2 ^ delta := by
    calc (16 : ℝ) = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ delta := by
          apply pow_le_pow_right₀ (by norm_num) hdelta
  have h3 : (3 / 4 : ℝ) ^ s / 2 ^ delta ≤ 1 / 16 := by
    rw [div_le_iff₀ (by positivity : (0:ℝ) < 2 ^ delta)]
    nlinarith [h1, h2]
  linarith [h3, show (1 : ℝ) / 16 < 512 / 6561 by norm_num]

/-- delta = 2 box s-range: s >= 5 gives (3/4)^s/4 < 512/6561. -/
theorem vy_delta2_lt_of_s_ge_five {s : ℕ} (hs : 5 ≤ s) :
    (3 / 4 : ℝ) ^ s / 2 ^ 2 < 512 / 6561 := by
  have h1 : (3 / 4 : ℝ) ^ s ≤ (3 / 4) ^ 5 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hs
  norm_num at h1 ⊢
  linarith

/-- delta = 3 box s-range: s >= 2 gives (3/4)^s/8 < 512/6561. -/
theorem vy_delta3_lt_of_s_ge_two {s : ℕ} (hs : 2 ≤ s) :
    (3 / 4 : ℝ) ^ s / 2 ^ 3 < 512 / 6561 := by
  have h1 : (3 / 4 : ℝ) ^ s ≤ (3 / 4) ^ 2 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hs
  norm_num at h1 ⊢
  linarith

/-- XU upper bound in the box: a >= 1, t <= 7 gives
    (3/4)^a (3/2)^t <= 6561/512. -/
theorem xu_le_box {a t : ℕ} (ha : 1 ≤ a) (ht : t ≤ 7) :
    (3 / 4 : ℝ) ^ a * (3 / 2) ^ t ≤ 6561 / 512 := by
  have h1 : (3 / 4 : ℝ) ^ a ≤ 3 / 4 := by
    calc (3 / 4 : ℝ) ^ a ≤ (3 / 4) ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) ha
      _ = 3 / 4 := by norm_num
  have h2 : (3 / 2 : ℝ) ^ t ≤ (3 / 2) ^ 7 :=
    pow_le_pow_right₀ (by norm_num) ht
  have h3 := mul_le_mul h1 h2 (by positivity) (by positivity)
  norm_num at h3 ⊢
  linarith

end CollatzConjecture.QBCdeaDeltaGe2Range
