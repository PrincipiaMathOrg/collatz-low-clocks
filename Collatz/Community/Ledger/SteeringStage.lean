import Mathlib
import Collatz.Community.Ledger.PairWalkBranch

/-! Branch-by-mod-4 steering stage deterministic pieces
(delegate lean-d5801b238ecc; source n-2e2e0af59a secs.1-3).
(a) Stage transitions from (2,m), m odd, choosing the first branch
by m mod 4, with exact affine form m2 * 2^s = 3*m + c,
s = v + v2 + 2 >= 3, c = 2^(v+1) - 1 (m = 3 mod 4) or
c = 1 - 2^(v+1) (m = 1 mod 4), or the hit case m1 = -1 / m1 = 1.
(b) |m2| < |m| for |m| >= 3, and for |m| > 75 the ratio bound
(|m2|/|m|)^43 * 2^(20*s) <= 1, i.e. |m2|/|m| <= 2^(-s/2.15)
with 2.15 = 43/20 (rational surrogate form).
(c) Generic lower branch bound Zsq' >= (c*A/2) * Zsq - 1/2.
No probability claim is made here. -/

namespace CollatzConjecture.SteeringStage

open CollatzConjecture.PairWalkBranch
open CollatzConjecture.PairWalkWordCount

/-- Stage from `(2, m)`, `m = 3 mod 4`: first branch `p = true`
lands even at `k = 3`; halving `v >= 1` times reaches odd `m1`;
either `m1 = -1` (hit) or the `p = false` branch to `k = 2` plus
`v2` halvings reaches odd `m2` with the exact affine form. -/
theorem stage_three_mod_four {m : ℤ} (hm : m % 4 = 3) :
    ∃ v : ℕ, ∃ m1 : ℤ, 1 ≤ v ∧ Odd m1
      ∧ (3 * m - 1) / 2 = 2 ^ v * m1
      ∧ pairStep 2 m true = (3, (3 * m - 1) / 2)
      ∧ (m1 = -1 ∨ ∃ v2 : ℕ, ∃ m2 : ℤ, Odd m2
          ∧ (m1 + 1) / 2 = 2 ^ v2 * m2
          ∧ m2 * 2 ^ (v + v2 + 2) = 3 * m + (2 ^ (v + 1) - 1)) := by
  have hodd : Odd m := ⟨2 * (m / 4) + 1, by omega⟩
  have heven : Even ((3 * m - 1) / 2) := by
    obtain ⟨t, ht⟩ : ∃ t : ℤ, m = 4 * t + 3 := ⟨m / 4, by omega⟩
    refine ⟨3 * t + 2, ?_⟩
    omega
  have hne : (3 * m - 1) / 2 ≠ 0 := by
    intro h0
    have : 3 * m - 1 = 0 ∨ 3 * m - 1 = 1 := by omega
    omega
  obtain ⟨v, m1, hm1, hv⟩ := exists_pow_mul_odd hne
  have hv1 : 1 ≤ v := by
    by_contra hlt
    interval_cases v
    simp at hv
    rw [hv] at heven
    exact Int.not_even_iff_odd.mpr hm1 heven
  refine ⟨v, m1, hv1, hm1, hv, ?_, ?_⟩
  · unfold pairStep
    rw [if_neg (Int.not_even_iff_odd.mpr hodd)]
    norm_num
  · by_cases hhit : m1 = -1
    · exact Or.inl hhit
    · right
      have hne2 : (m1 + 1) / 2 ≠ 0 := by
        intro h0
        obtain ⟨t, ht⟩ := hm1
        omega
      obtain ⟨v2, m2, hm2, hv2⟩ := exists_pow_mul_odd hne2
      refine ⟨v2, m2, hm2, hv2, ?_⟩
      have h1 : 2 ^ v * m1 * 2 = 3 * m - 1 := by
        rw [← hv]
        obtain ⟨t, ht⟩ : ∃ t : ℤ, m = 4 * t + 3 := ⟨m / 4, by omega⟩
        omega
      have h2 : 2 ^ v2 * m2 * 2 = m1 + 1 := by
        rw [← hv2]
        obtain ⟨t, ht⟩ := hm1
        omega
      have hpow : (2 : ℤ) ^ (v + v2 + 2)
          = 2 ^ v * 2 ^ v2 * 4 := by
        rw [pow_add, pow_add]
        ring
      rw [hpow]
      linear_combination h1 + (2 ^ v * 2) * h2

/-- Stage from `(2, m)`, `m = 1 mod 4`: first branch `p = false`
lands even at `k = 1`; halving `v >= 1` times reaches odd `m1`;
either `m1 = 1` (hit) or the `p = true` branch to `k = 2` plus
`v2` halvings reaches odd `m2` with the exact affine form. -/
theorem stage_one_mod_four {m : ℤ} (hm : m % 4 = 1) :
    ∃ v : ℕ, ∃ m1 : ℤ, 1 ≤ v ∧ Odd m1
      ∧ (3 * m + 1) / 2 = 2 ^ v * m1
      ∧ pairStep 2 m false = (1, (3 * m + 1) / 2)
      ∧ (m1 = 1 ∨ ∃ v2 : ℕ, ∃ m2 : ℤ, Odd m2
          ∧ (m1 - 1) / 2 = 2 ^ v2 * m2
          ∧ m2 * 2 ^ (v + v2 + 2) = 3 * m + (1 - 2 ^ (v + 1))) := by
  have hodd : Odd m := ⟨2 * (m / 4), by omega⟩
  have heven : Even ((3 * m + 1) / 2) := by
    obtain ⟨t, ht⟩ : ∃ t : ℤ, m = 4 * t + 1 := ⟨m / 4, by omega⟩
    refine ⟨3 * t + 1, ?_⟩
    omega
  have hne : (3 * m + 1) / 2 ≠ 0 := by
    intro h0
    have : 3 * m + 1 = 0 ∨ 3 * m + 1 = 1 := by omega
    omega
  obtain ⟨v, m1, hm1, hv⟩ := exists_pow_mul_odd hne
  have hv1 : 1 ≤ v := by
    by_contra hlt
    interval_cases v
    simp at hv
    rw [hv] at heven
    exact Int.not_even_iff_odd.mpr hm1 heven
  refine ⟨v, m1, hv1, hm1, hv, ?_, ?_⟩
  · unfold pairStep
    rw [if_neg (Int.not_even_iff_odd.mpr hodd)]
    norm_num
  · by_cases hhit : m1 = 1
    · exact Or.inl hhit
    · right
      have hne2 : (m1 - 1) / 2 ≠ 0 := by
        intro h0
        obtain ⟨t, ht⟩ := hm1
        omega
      obtain ⟨v2, m2, hm2, hv2⟩ := exists_pow_mul_odd hne2
      refine ⟨v2, m2, hm2, hv2, ?_⟩
      have h1 : 2 ^ v * m1 * 2 = 3 * m + 1 := by
        rw [← hv]
        obtain ⟨t, ht⟩ : ∃ t : ℤ, m = 4 * t + 1 := ⟨m / 4, by omega⟩
        omega
      have h2 : 2 ^ v2 * m2 * 2 = m1 - 1 := by
        rw [← hv2]
        obtain ⟨t, ht⟩ := hm1
        omega
      have hpow : (2 : ℤ) ^ (v + v2 + 2)
          = 2 ^ v * 2 ^ v2 * 4 := by
        rw [pow_add, pow_add]
        ring
      rw [hpow]
      linear_combination h1 + (2 ^ v * 2) * h2

/-- Absolute stage bound from the affine form:
`|m2| * 2^s <= 3 * |m| + |c|`. -/
theorem stage_abs_le {m m2 c : ℤ} {s : ℕ}
    (haff : m2 * 2 ^ s = 3 * m + c) :
    |(m2 : ℝ)| * 2 ^ s ≤ 3 * |(m : ℝ)| + |(c : ℝ)| := by
  have h : |(m2 : ℝ)| * 2 ^ s = |(3 * m + c : ℤ)| := by
    rw [← haff]
    push_cast
    rw [abs_mul, abs_pow]
    norm_num
  rw [h]
  push_cast
  calc |(3 : ℝ) * m + c| ≤ |(3 : ℝ) * m| + |(c : ℝ)| :=
        abs_add_le _ _
    _ = 3 * |(m : ℝ)| + |(c : ℝ)| := by
        rw [abs_mul]
        norm_num

/-- Stage contraction: `|m2| < |m|` for `|m| >= 3`, `s >= 3`,
`|c| <= 2^(s-1) - 1` in the form `2 * |c| <= 2^s - 2`. -/
theorem stage_abs_lt {m m2 c : ℤ} {s : ℕ}
    (haff : m2 * 2 ^ s = 3 * m + c) (hs : 3 ≤ s)
    (hm : 3 ≤ |(m : ℝ)|)
    (hc : 2 * |(c : ℝ)| ≤ 2 ^ s - 2) :
    |(m2 : ℝ)| < |(m : ℝ)| := by
  have hP : (8 : ℝ) ≤ 2 ^ s := by
    calc (8 : ℝ) = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ s :=
          pow_le_pow_right₀ (by norm_num) hs
  have hle := stage_abs_le haff
  by_contra hcon
  push_neg at hcon
  have hmul : |(m : ℝ)| * 2 ^ s ≤ |(m2 : ℝ)| * 2 ^ s :=
    mul_le_mul_of_nonneg_right hcon (by positivity)
  nlinarith [hle, hc, hP, hm, hmul,
    mul_le_mul_of_nonneg_left hm (show (0 : ℝ) ≤ 2 ^ s - 3 by
      linarith [hP])]

set_option maxRecDepth 10000 in
/-- Ratio bound in rational surrogate form: for `|m| > 75`,
`(|m2| / |m|)^43 * 2^(20*s) <= 1`, i.e.
`|m2| / |m| <= 2^(-s / 2.15)` with `2.15 = 43 / 20`.
Cases `s = 3`, `s = 4`, `s >= 5` as in n-2e2e0af59a sec.2. -/
theorem stage_ratio_pow43 {m m2 c : ℤ} {v v2 : ℕ}
    (haff : m2 * 2 ^ (v + v2 + 2) = 3 * m + c)
    (hv : 1 ≤ v) (hm2 : m2 ≠ 0)
    (hm : 75 < |(m : ℝ)|)
    (hc : |(c : ℝ)| ≤ 2 ^ (v + 1) - 1) :
    (|(m2 : ℝ)| / |(m : ℝ)|) ^ 43
      * 2 ^ (20 * (v + v2 + 2)) ≤ 1 := by
  set s : ℕ := v + v2 + 2 with hsdef
  have hs3 : 3 ≤ s := by omega
  have hm76 : (76 : ℝ) ≤ |(m : ℝ)| := by
    have h := Int.add_one_le_of_lt (show (75 : ℤ) < |m| by
      exact_mod_cast hm)
    have hcast : ((|m| : ℤ) : ℝ) = |(m : ℝ)| := by
      push_cast
      rfl
    rw [← hcast]
    exact_mod_cast h
  have hmpos : (0 : ℝ) < |(m : ℝ)| := by linarith [hm76]
  have hle := stage_abs_le haff
  have hratio : |(m2 : ℝ)| / |(m : ℝ)|
      ≤ (3 * |(m : ℝ)| + |(c : ℝ)|) / (2 ^ s * |(m : ℝ)|) := by
    have hden : (0 : ℝ) < 2 ^ s * |(m : ℝ)| := by positivity
    calc |(m2 : ℝ)| / |(m : ℝ)|
        = (|(m2 : ℝ)| * 2 ^ s) / (2 ^ s * |(m : ℝ)|) := by
          field_simp
      _ ≤ (3 * |(m : ℝ)| + |(c : ℝ)|) / (2 ^ s * |(m : ℝ)|) := by
          rw [div_le_iff₀ hden, div_mul_cancel₀ _ (ne_of_gt hden)]
          exact hle
  have hpow2v : (2 : ℝ) ^ (v + 1) ≤ 2 ^ (s - 1) := by
    apply pow_le_pow_right₀ (by norm_num)
    omega
  by_cases hs : s = 3
  · have hv1 : v = 1 := by omega
    have hc3 : |(c : ℝ)| ≤ 3 := by
      rw [hv1] at hc
      norm_num at hc ⊢
      linarith [hc]
    have hbound : |(m2 : ℝ)| / |(m : ℝ)| ≤ 231 / 608 := by
      refine le_trans hratio ?_
      rw [hs]
      norm_num
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 8 * |(m : ℝ)|)]
      nlinarith [hc3, hm76]
    calc (|(m2 : ℝ)| / |(m : ℝ)|) ^ 43
          * 2 ^ (20 * s)
        ≤ (231 / 608 : ℝ) ^ 43 * 2 ^ 60 := by
          rw [show 20 * s = 60 by omega]
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (by positivity) hbound 43)
            (show (0 : ℝ) ≤ 2 ^ 60 by positivity)
      _ ≤ 1 := by norm_num
  · by_cases hs4 : s = 4
    · have hvle : v ≤ 2 := by omega
      have hc7 : |(c : ℝ)| ≤ 7 := by
        have h2v : (2 : ℝ) ^ (v + 1) ≤ 8 := by
          calc (2 : ℝ) ^ (v + 1) ≤ 2 ^ 3 :=
                pow_le_pow_right₀ (by norm_num) (by omega)
            _ = 8 := by norm_num
        linarith [hc, h2v]
      have hbound : |(m2 : ℝ)| / |(m : ℝ)| ≤ 235 / 1216 := by
        refine le_trans hratio ?_
        rw [hs4]
        norm_num
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < 16 * |(m : ℝ)|)]
        nlinarith [hc7, hm76]
      calc (|(m2 : ℝ)| / |(m : ℝ)|) ^ 43
            * 2 ^ (20 * s)
          ≤ (235 / 1216 : ℝ) ^ 43 * 2 ^ 80 := by
            rw [show 20 * s = 80 by omega]
            exact mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (by positivity) hbound 43)
              (show (0 : ℝ) ≤ 2 ^ 80 by positivity)
        _ ≤ 1 := by norm_num
    · have hs5 : 5 ≤ s := by omega
      have hc_half : |(c : ℝ)| ≤ 2 ^ s / 2 - 1 := by
        have hsplit : (2 : ℝ) ^ s = 2 * 2 ^ (s - 1) := by
          conv_lhs => rw [show s = (s - 1) + 1 by omega]
          rw [pow_succ]
          ring
        linarith [hc, hpow2v, hsplit]
      have hm2abs : (1 : ℝ) ≤ |(m2 : ℝ)| := by
        have h : (1 : ℤ) ≤ |m2| := by
          have hpos := abs_pos.mpr hm2
          omega
        have hcast : ((|m2| : ℤ) : ℝ) = |(m2 : ℝ)| := by
          push_cast
          rfl
        rw [← hcast]
        exact_mod_cast h
      have hPpos : (0 : ℝ) < 2 ^ s := by positivity
      have hkey : 2 ^ s / 2 < 3 * |(m : ℝ)| := by
        have h1 : 2 ^ s ≤ |(m2 : ℝ)| * 2 ^ s := by
          calc (2 : ℝ) ^ s = 1 * 2 ^ s := by ring
            _ ≤ |(m2 : ℝ)| * 2 ^ s :=
                mul_le_mul_of_nonneg_right hm2abs (le_of_lt hPpos)
        nlinarith [hle, hc_half, h1]
      have hbound : |(m2 : ℝ)| / |(m : ℝ)| < 6 / 2 ^ s := by
        rw [div_lt_iff₀ hmpos]
        have h2 : |(m2 : ℝ)| * 2 ^ s
            ≤ 3 * |(m : ℝ)| + (2 ^ s / 2 - 1) := by
          linarith [hle, hc_half]
        have h3 : |(m2 : ℝ)| < 6 * |(m : ℝ)| / 2 ^ s := by
          rw [lt_div_iff₀ hPpos]
          nlinarith [h2, hkey]
        calc |(m2 : ℝ)| < 6 * |(m : ℝ)| / 2 ^ s := h3
          _ = 6 / 2 ^ s * |(m : ℝ)| := by ring
      have h6 : (6 : ℝ) ^ 43 ≤ 2 ^ (23 * s) := by
        calc (6 : ℝ) ^ 43 ≤ 2 ^ 115 := by norm_num
          _ ≤ 2 ^ (23 * s) :=
              pow_le_pow_right₀ (by norm_num) (by omega)
      have hpow_bound : (|(m2 : ℝ)| / |(m : ℝ)|) ^ 43
          ≤ (6 / 2 ^ s) ^ 43 :=
        pow_le_pow_left₀ (by positivity) (le_of_lt hbound) 43
      calc (|(m2 : ℝ)| / |(m : ℝ)|) ^ 43
            * 2 ^ (20 * s)
          ≤ (6 / 2 ^ s) ^ 43 * 2 ^ (20 * s) :=
            mul_le_mul_of_nonneg_right hpow_bound (by positivity)
        _ = 6 ^ 43 / 2 ^ (23 * s) := by
            have hsplit : (2 : ℝ) ^ (s * 43)
                = 2 ^ (23 * s) * 2 ^ (20 * s) := by
              rw [← pow_add]
              congr 1
              ring
            rw [div_pow, ← pow_mul, hsplit]
            field_simp
        _ ≤ 1 := by
            rw [div_le_one (by positivity)]
            exact h6

/-- Generic lower branch bound (delegate (c) form): weight-squared
ratio `c`, successor absolute lower bound
`(A * |m| - B) / 2 <= |m'|`, budget `c * (Zweight k)^2 * B <= 1`;
then `(c * A / 2) * Zsq k m - 1 / 2 <= Zsq k' m'`. -/
theorem Zsq_branch_ge {k k' m m' : ℤ} {c A B : ℝ}
    (hw' : (Zweight k') ^ 2 = c * (Zweight k) ^ 2)
    (hm' : (A * |(m : ℝ)| - B) / 2 ≤ |(m' : ℝ)|)
    (hB : c * (Zweight k) ^ 2 * B ≤ 1) :
    (c * A / 2) * Zsq k m - 1 / 2 ≤ Zsq k' m' := by
  have h1 := mul_le_mul_of_nonneg_left hm' (sq_nonneg (Zweight k'))
  unfold Zsq
  rw [hw'] at h1 ⊢
  have hring : c * (Zweight k) ^ 2 * ((A * |(m : ℝ)| - B) / 2)
      = (c * A / 2) * ((Zweight k) ^ 2 * |(m : ℝ)|)
        - (c * (Zweight k) ^ 2 * B) / 2 := by ring
  linarith [h1, hB, hring]

#print axioms stage_three_mod_four
#print axioms stage_one_mod_four
#print axioms stage_abs_lt
#print axioms stage_ratio_pow43
#print axioms Zsq_branch_ge

end CollatzConjecture.SteeringStage
