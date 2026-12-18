import Mathlib
import Collatz.Community.Ledger.PairWalkEvenRun
import Collatz.Community.Ledger.PairWalkWordCount

/-! Pair-walk branch multiplier and v2-drop deterministic pieces
(delegate lean-582aee7c0924; source n-0d0b8da311 sec.1-2).
Zsq k m = |m| * 3^(-|k-2|) (the theta=1 scale, square of the
PairWalkWordCount Z). Branchwise: Zsq' <= a * Zsq + 1/2 with
a in {1/2, 3/2} per the transition table, a = 1/2 for both branches
at k = 2, m odd. Also: v2 drop at k = 2, m even nonzero (factorization
form), and the LTE bound 2^(v2 (3^d - 1)) <= 4 * d in factorization
form. No probability or optional-stopping claim is made here. -/

namespace CollatzConjecture.PairWalkBranch

open CollatzConjecture.PairWalkEvenRun
open CollatzConjecture.PairWalkWordCount

/-- Pair-walk transition on `(k, m)` with branch `p`, exactly the
n-6e1bb3e76e table. -/
def pairStep (k m : ℤ) (p : Bool) : ℤ × ℤ :=
  if Even m then
    if p then (k, (3 * m + Ck k) / 2) else (k, m / 2)
  else if 2 < k then
    if p then (k + 1, (3 * m - 1) / 2) else (k - 1, (m + 3 ^ (k - 3).toNat) / 2)
  else if k < 2 then
    if p then (k + 1, (m - 3 ^ (1 - k).toNat) / 2) else (k - 1, (3 * m + 1) / 2)
  else
    if p then (3, (3 * m - 1) / 2) else (1, (3 * m + 1) / 2)

/-- Branch multiplier `a` of n-0d0b8da311 sec.1: `3/2` on the
even p=1 branch and on odd toward branches, `1/2` otherwise
(in particular both branches at `k = 2`, `m` odd). -/
noncomputable def branchA (k m : ℤ) (p : Bool) : ℝ :=
  if Even m then
    if p then 3 / 2 else 1 / 2
  else if 2 < k then
    if p then 1 / 2 else 3 / 2
  else if k < 2 then
    if p then 3 / 2 else 1 / 2
  else 1 / 2

/-- Squared Lyapunov scale `Zsq k m = |m| * 3^(-|k-2|)`. -/
noncomputable def Zsq (k m : ℤ) : ℝ :=
  (Zweight k) ^ 2 * |(m : ℝ)|

theorem Zsq_eq_div (k m : ℤ) :
    Zsq k m = |(m : ℝ)| / (3 : ℝ) ^ |k - 2|.toNat := by
  have h := Z_sq k m
  unfold Z at h
  rw [mul_pow] at h
  unfold Zsq
  rw [← h, Real.sq_sqrt (abs_nonneg _)]

theorem Zsq_nonneg (k m : ℤ) : 0 ≤ Zsq k m :=
  mul_nonneg (sq_nonneg _) (abs_nonneg _)

/-- Generic branch bound: weight-squared ratio `c`, successor
absolute bound `|m'| <= (A * |m| + B) / 2`, injection budget
`c * (Zweight k)^2 * B <= 1`; then `Zsq k' m' <= (c * A / 2) * Zsq k m
+ 1 / 2`. -/
theorem Zsq_branch_le {k k' m m' : ℤ} {c A B : ℝ}
    (hw' : (Zweight k') ^ 2 = c * (Zweight k) ^ 2)
    (hm' : |(m' : ℝ)| ≤ (A * |(m : ℝ)| + B) / 2)
    (hB : c * (Zweight k) ^ 2 * B ≤ 1) :
    Zsq k' m' ≤ (c * A / 2) * Zsq k m + 1 / 2 := by
  have h1 := mul_le_mul_of_nonneg_left hm' (sq_nonneg (Zweight k'))
  unfold Zsq
  rw [hw'] at h1 ⊢
  have hring : c * (Zweight k) ^ 2 * ((A * |(m : ℝ)| + B) / 2)
      = (c * A / 2) * ((Zweight k) ^ 2 * |(m : ℝ)|)
        + (c * (Zweight k) ^ 2 * B) / 2 := by ring
  linarith [h1, hB, hring]

/-- Weight-squared ratio toward `k = 2` is `3`. -/
theorem Zweight_sq_toward {k k' : ℤ}
    (h : |k' - 2|.toNat = |k - 2|.toNat - 1) (hn : 1 ≤ |k - 2|.toNat) :
    (Zweight k') ^ 2 = 3 * (Zweight k) ^ 2 := by
  rw [Zweight_of_exp_pred h hn, mul_pow, Real.sq_sqrt (by norm_num)]

/-- Weight-squared ratio away from `k = 2` is `1 / 3`. -/
theorem Zweight_sq_away {k k' : ℤ}
    (h : |k' - 2|.toNat = |k - 2|.toNat + 1) :
    (Zweight k') ^ 2 = (1 / 3) * (Zweight k) ^ 2 := by
  rw [Zweight_of_exp_succ h, div_pow, Real.sq_sqrt (by norm_num)]
  ring

/-- Injection budget at the toward branch:
`3 * (Zweight k)^2 * 3^(|k-2|-1) = 1`. -/
theorem toward_budget {k : ℤ} (hn : 1 ≤ |k - 2|.toNat) :
    3 * (Zweight k) ^ 2 * (3 : ℝ) ^ (|k - 2|.toNat - 1) ≤ 1 := by
  have h3n : (3 : ℝ) ^ |k - 2|.toNat
      = 3 * (3 : ℝ) ^ (|k - 2|.toNat - 1) := by
    conv_lhs => rw [show |k - 2|.toNat
      = (|k - 2|.toNat - 1) + 1 by omega]
    rw [pow_succ]
    ring
  have heq : 3 * (Zweight k) ^ 2 * (3 : ℝ) ^ (|k - 2|.toNat - 1)
      = (Zweight k) ^ 2 * (3 : ℝ) ^ |k - 2|.toNat := by
    rw [h3n]
    ring
  rw [heq, Zweight_sq_mul]

/-- Injection budget with `B = 1` and ratio `1 / 3`. -/
theorem away_budget (k : ℤ) :
    (1 / 3 : ℝ) * (Zweight k) ^ 2 * 1 ≤ 1 := by
  have h1 : (Zweight k) ^ 2 ≤ 1 := by
    have hw := Zweight_le_one k
    have hw0 := Zweight_nonneg k
    nlinarith [hw, hw0]
  linarith [h1]

/-- Main branch bound (delegate (a)): for every `(k, m)` and branch
`p`, `Zsq` at `pairStep k m p` is at most `branchA k m p * Zsq k m
+ 1 / 2`, with `branchA` given by the table (so `a = 1 / 2` on both
branches at `k = 2`, `m` odd). -/
theorem Zsq_pairStep_le (k m : ℤ) (p : Bool) :
    Zsq (pairStep k m p).1 (pairStep k m p).2
      ≤ branchA k m p * Zsq k m + 1 / 2 := by
  unfold pairStep branchA
  by_cases heven : Even m
  · rw [if_pos heven, if_pos heven]
    cases p with
    | false =>
        simp only [Bool.false_eq_true, if_false]
        have hm' : |((m / 2 : ℤ) : ℝ)|
            ≤ (1 * |(m : ℝ)| + 0) / 2 := by
          have hdvd : (2 : ℤ) ∣ m := even_iff_two_dvd.mp heven
          have h := abs_cast_div_two_le hdvd (le_refl |(m : ℝ)|)
          linarith [h]
        have h := Zsq_branch_le (k := k) (k' := k) (m := m) (m' := m / 2)
          (c := 1) (A := 1) (B := 0) (by ring) hm' (by norm_num)
        have hcoef : (1 : ℝ) * 1 / 2 = 1 / 2 := by norm_num
        rw [hcoef] at h
        exact h
    | true =>
        simp only [if_true]
        have hdvd : (2 : ℤ) ∣ 3 * m + Ck k := by
          obtain ⟨t, ht⟩ := heven
          obtain ⟨s, hs⟩ := Ck_even k
          exact ⟨3 * t + s, by omega⟩
        have hm' : |(((3 * m + Ck k) / 2 : ℤ) : ℝ)|
            ≤ (3 * |(m : ℝ)| + |(Ck k : ℝ)|) / 2 := by
          have hnum : |((3 * m + Ck k : ℤ) : ℝ)|
              ≤ 3 * |(m : ℝ)| + |(Ck k : ℝ)| := by
            push_cast
            refine le_trans (abs_add_le _ _) ?_
            rw [abs_mul]
            norm_num
          exact abs_cast_div_two_le hdvd hnum
        have hB : (1 : ℝ) * (Zweight k) ^ 2 * |(Ck k : ℝ)| ≤ 1 := by
          have habs : |(Ck k : ℝ)| ≤ (3 : ℝ) ^ |k - 2|.toNat := by
            have h := Ck_abs_le k
            have hcast : ((|Ck k| : ℤ) : ℝ)
                ≤ ((3 ^ |k - 2|.toNat : ℤ) : ℝ) := by
              exact_mod_cast h
            push_cast at hcast
            exact hcast
          calc (1 : ℝ) * (Zweight k) ^ 2 * |(Ck k : ℝ)|
              = (Zweight k) ^ 2 * |(Ck k : ℝ)| := by ring
            _ ≤ (Zweight k) ^ 2 * (3 : ℝ) ^ |k - 2|.toNat :=
                mul_le_mul_of_nonneg_left habs (sq_nonneg _)
            _ = 1 := Zweight_sq_mul k
        have h := Zsq_branch_le (k := k) (k' := k) (m := m)
          (m' := (3 * m + Ck k) / 2) (c := 1) (A := 3)
          (B := |(Ck k : ℝ)|) (by ring) hm' hB
        have hcoef : (1 : ℝ) * 3 / 2 = 3 / 2 := by norm_num
        rw [hcoef] at h
        exact h
  · have hodd : Odd m := Int.not_even_iff_odd.mp heven
    rw [if_neg heven, if_neg heven]
    by_cases hk : 2 < k
    · rw [if_pos hk, if_pos hk]
      have habs : |k - 2| = k - 2 := abs_of_nonneg (by omega)
      have hn : 1 ≤ |k - 2|.toNat := by rw [habs]; omega
      cases p with
      | false =>
          simp only [Bool.false_eq_true, if_false]
          -- toward branch, a = 3/2
          have hexp : |(k - 1) - 2|.toNat = |k - 2|.toNat - 1 := by
            have h1 : |(k - 1) - 2| = k - 3 := by
              rw [show k - 1 - 2 = k - 3 by ring,
                abs_of_nonneg (by omega)]
            rw [h1, habs]; omega
          have hC0exp : (k - 3).toNat = |k - 2|.toNat - 1 := by
            rw [habs]; omega
          have hdvd : (2 : ℤ) ∣ m + 3 ^ (k - 3).toNat := by
            obtain ⟨t, ht⟩ := hodd
            obtain ⟨s, hs⟩ : Odd ((3 : ℤ) ^ (k - 3).toNat) :=
              Odd.pow (by norm_num)
            exact ⟨t + s + 1, by omega⟩
          have hm' : |(((m + 3 ^ (k - 3).toNat) / 2 : ℤ) : ℝ)|
              ≤ (1 * |(m : ℝ)|
                  + (3 : ℝ) ^ (|k - 2|.toNat - 1)) / 2 := by
            have hnum : |((m + 3 ^ (k - 3).toNat : ℤ) : ℝ)|
                ≤ |(m : ℝ)| + (3 : ℝ) ^ (|k - 2|.toNat - 1) := by
              rw [hC0exp]
              push_cast
              refine le_trans (abs_add_le _ _) ?_
              have hpos : (0 : ℝ) ≤ (3 : ℝ) ^ (|k - 2|.toNat - 1) := by
                positivity
              rw [abs_of_nonneg hpos]
            have h := abs_cast_div_two_le hdvd hnum
            linarith [h]
          have h := Zsq_branch_le (k := k) (k' := k - 1) (m := m)
            (m' := (m + 3 ^ (k - 3).toNat) / 2) (c := 3) (A := 1)
            (B := (3 : ℝ) ^ (|k - 2|.toNat - 1))
            (Zweight_sq_toward hexp hn) hm' (toward_budget hn)
          have hcoef : (3 : ℝ) * 1 / 2 = 3 / 2 := by norm_num
          rw [hcoef] at h
          exact h
      | true =>
          simp only [if_true]
          -- away branch, a = 1/2
          have hexp : |(k + 1) - 2|.toNat = |k - 2|.toNat + 1 := by
            have h1 : |(k + 1) - 2| = k - 1 := by
              rw [show k + 1 - 2 = k - 1 by ring,
                abs_of_nonneg (by omega)]
            rw [h1, habs]; omega
          have hdvd : (2 : ℤ) ∣ 3 * m - 1 := by
            obtain ⟨t, ht⟩ := hodd
            exact ⟨3 * t + 1, by omega⟩
          have hm' : |(((3 * m - 1) / 2 : ℤ) : ℝ)|
              ≤ (3 * |(m : ℝ)| + 1) / 2 := by
            have hnum : |((3 * m - 1 : ℤ) : ℝ)|
                ≤ 3 * |(m : ℝ)| + 1 := by
              push_cast
              refine le_trans (abs_sub _ _) ?_
              rw [abs_mul]
              norm_num
            exact abs_cast_div_two_le hdvd hnum
          have h := Zsq_branch_le (k := k) (k' := k + 1) (m := m)
            (m' := (3 * m - 1) / 2) (c := 1 / 3) (A := 3) (B := 1)
            (Zweight_sq_away hexp) hm' (away_budget k)
          have hcoef : (1 / 3 : ℝ) * 3 / 2 = 1 / 2 := by norm_num
          rw [hcoef] at h
          exact h
    · rw [if_neg hk, if_neg hk]
      by_cases hk2 : k < 2
      · rw [if_pos hk2, if_pos hk2]
        have habs : |k - 2| = 2 - k := by
          rw [abs_of_neg (by omega : k - 2 < 0)]; ring
        have hn : 1 ≤ |k - 2|.toNat := by rw [habs]; omega
        cases p with
        | false =>
            simp only [Bool.false_eq_true, if_false]
            -- away branch, a = 1/2
            have hexp : |(k - 1) - 2|.toNat = |k - 2|.toNat + 1 := by
              have h1 : |(k - 1) - 2| = 3 - k := by
                rw [show k - 1 - 2 = k - 3 by ring,
                  abs_of_neg (by omega)]; ring
              rw [h1, habs]; omega
            have hdvd : (2 : ℤ) ∣ 3 * m + 1 := by
              obtain ⟨t, ht⟩ := hodd
              exact ⟨3 * t + 2, by omega⟩
            have hm' : |(((3 * m + 1) / 2 : ℤ) : ℝ)|
                ≤ (3 * |(m : ℝ)| + 1) / 2 := by
              have hnum : |((3 * m + 1 : ℤ) : ℝ)|
                  ≤ 3 * |(m : ℝ)| + 1 := by
                push_cast
                refine le_trans (abs_add_le _ _) ?_
                rw [abs_mul]
                norm_num
              exact abs_cast_div_two_le hdvd hnum
            have h := Zsq_branch_le (k := k) (k' := k - 1) (m := m)
              (m' := (3 * m + 1) / 2) (c := 1 / 3) (A := 3) (B := 1)
              (Zweight_sq_away hexp) hm' (away_budget k)
            have hcoef : (1 / 3 : ℝ) * 3 / 2 = 1 / 2 := by norm_num
            rw [hcoef] at h
            exact h
        | true =>
            simp only [if_true]
            -- toward branch, a = 3/2
            have hexp : |(k + 1) - 2|.toNat = |k - 2|.toNat - 1 := by
              have h1 : |(k + 1) - 2| = 1 - k := by
                rw [show k + 1 - 2 = k - 1 by ring,
                  abs_of_nonpos (by omega)]; ring
              rw [h1, habs]; omega
            have hC0exp : (1 - k).toNat = |k - 2|.toNat - 1 := by
              rw [habs]; omega
            have hdvd : (2 : ℤ) ∣ m - 3 ^ (1 - k).toNat := by
              obtain ⟨t, ht⟩ := hodd
              obtain ⟨s, hs⟩ : Odd ((3 : ℤ) ^ (1 - k).toNat) :=
                Odd.pow (by norm_num)
              exact ⟨t - s, by omega⟩
            have hm' : |(((m - 3 ^ (1 - k).toNat) / 2 : ℤ) : ℝ)|
                ≤ (1 * |(m : ℝ)|
                    + (3 : ℝ) ^ (|k - 2|.toNat - 1)) / 2 := by
              have hnum : |((m - 3 ^ (1 - k).toNat : ℤ) : ℝ)|
                  ≤ |(m : ℝ)| + (3 : ℝ) ^ (|k - 2|.toNat - 1) := by
                rw [hC0exp]
                push_cast
                refine le_trans (abs_sub _ _) ?_
                have hpos : (0 : ℝ)
                    ≤ (3 : ℝ) ^ (|k - 2|.toNat - 1) := by positivity
                rw [abs_of_nonneg hpos]
              have h := abs_cast_div_two_le hdvd hnum
              linarith [h]
            have h := Zsq_branch_le (k := k) (k' := k + 1) (m := m)
              (m' := (m - 3 ^ (1 - k).toNat) / 2) (c := 3) (A := 1)
              (B := (3 : ℝ) ^ (|k - 2|.toNat - 1))
              (Zweight_sq_toward hexp hn) hm' (toward_budget hn)
            have hcoef : (3 : ℝ) * 1 / 2 = 3 / 2 := by norm_num
            rw [hcoef] at h
            exact h
      · -- k = 2, m odd: both branches a = 1/2
        have hk2eq : k = 2 := by omega
        subst hk2eq
        rw [if_neg hk2, if_neg hk2]
        have hw2 : Zweight 2 = 1 := by simp [Zweight]
        have hw1 : (Zweight 1) ^ 2 = (1 / 3) * (Zweight 2) ^ 2 := by
          have h1 : Zweight 1 = (Real.sqrt 3)⁻¹ := by simp [Zweight]
          rw [h1, hw2, inv_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
          norm_num
        have hw3 : (Zweight 3) ^ 2 = (1 / 3) * (Zweight 2) ^ 2 := by
          have h3 : Zweight 3 = (Real.sqrt 3)⁻¹ := by simp [Zweight]
          rw [h3, hw2, inv_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
          norm_num
        cases p with
        | false =>
            simp only [Bool.false_eq_true, if_false]
            have hdvd : (2 : ℤ) ∣ 3 * m + 1 := by
              obtain ⟨t, ht⟩ := hodd
              exact ⟨3 * t + 2, by omega⟩
            have hm' : |(((3 * m + 1) / 2 : ℤ) : ℝ)|
                ≤ (3 * |(m : ℝ)| + 1) / 2 := by
              have hnum : |((3 * m + 1 : ℤ) : ℝ)|
                  ≤ 3 * |(m : ℝ)| + 1 := by
                push_cast
                refine le_trans (abs_add_le _ _) ?_
                rw [abs_mul]
                norm_num
              exact abs_cast_div_two_le hdvd hnum
            have h := Zsq_branch_le (k := 2) (k' := 1) (m := m)
              (m' := (3 * m + 1) / 2) (c := 1 / 3) (A := 3) (B := 1)
              hw1 hm' (away_budget 2)
            have hcoef : (1 / 3 : ℝ) * 3 / 2 = 1 / 2 := by norm_num
            rw [hcoef] at h
            exact h
        | true =>
            simp only [if_true]
            have hdvd : (2 : ℤ) ∣ 3 * m - 1 := by
              obtain ⟨t, ht⟩ := hodd
              exact ⟨3 * t + 1, by omega⟩
            have hm' : |(((3 * m - 1) / 2 : ℤ) : ℝ)|
                ≤ (3 * |(m : ℝ)| + 1) / 2 := by
              have hnum : |((3 * m - 1 : ℤ) : ℝ)|
                  ≤ 3 * |(m : ℝ)| + 1 := by
                push_cast
                refine le_trans (abs_sub _ _) ?_
                rw [abs_mul]
                norm_num
              exact abs_cast_div_two_le hdvd hnum
            have h := Zsq_branch_le (k := 2) (k' := 3) (m := m)
              (m' := (3 * m - 1) / 2) (c := 1 / 3) (A := 3) (B := 1)
              hw3 hm' (away_budget 2)
            have hcoef : (1 / 3 : ℝ) * 3 / 2 = 1 / 2 := by norm_num
            rw [hcoef] at h
            exact h

/-- `branchA` values: always `1 / 2` or `3 / 2`, and `1 / 2` on both
branches at `k = 2`, `m` odd. -/
theorem branchA_values (k m : ℤ) (p : Bool) :
    branchA k m p = 1 / 2 ∨ branchA k m p = 3 / 2 := by
  unfold branchA
  split_ifs <;> simp

theorem branchA_two_odd {m : ℤ} (hm : Odd m) (p : Bool) :
    branchA 2 m p = 1 / 2 := by
  unfold branchA
  rw [if_neg (Int.not_even_iff_odd.mpr hm)]
  norm_num

/-- v2 drop at `k = 2`, `m` even nonzero (delegate (b),
factorization form): `m = 2^j * u`, `u` odd, `j >= 1`, and both
successors `m / 2`, `3 * m / 2` have valuation exactly `j - 1`. -/
theorem v2_drop_two {m : ℤ} (hm : Even m) (hm0 : m ≠ 0) :
    ∃ j : ℕ, ∃ u : ℤ, Odd u ∧ 1 ≤ j ∧ m = 2 ^ j * u
      ∧ m / 2 = 2 ^ (j - 1) * u
      ∧ (3 * m + Ck 2) / 2 = 2 ^ (j - 1) * (3 * u) := by
  obtain ⟨j, u, hu, hmj⟩ := exists_pow_mul_odd hm0
  have hj : 1 ≤ j := by
    by_contra hj0
    push_neg at hj0
    interval_cases j
    simp at hmj
    rw [hmj] at hm
    exact Int.not_even_iff_odd.mpr hu hm
  refine ⟨j, u, hu, hj, hmj, ?_, ?_⟩
  · have hfact : m = 2 * (2 ^ (j - 1) * u) := by
      rw [hmj]
      have hj' : (2 : ℤ) ^ j = 2 * 2 ^ (j - 1) := by
        conv_lhs => rw [show j = (j - 1) + 1 by omega]
        rw [pow_succ]
        ring
      rw [hj']
      ring
    omega
  · rw [Ck_two]
    have hfact : 3 * m + 0 = 2 * (2 ^ (j - 1) * (3 * u)) := by
      rw [hmj]
      have hj' : (2 : ℤ) ^ j = 2 * 2 ^ (j - 1) := by
        conv_lhs => rw [show j = (j - 1) + 1 by omega]
        rw [pow_succ]
        ring
      rw [hj']
      ring
    omega


/-- `9^t = 8 * s + 1` for some `s` (mod-8 input to LTE). -/
theorem nine_pow_eq (t : ℕ) : ∃ s : ℕ, 9 ^ t = 8 * s + 1 := by
  induction t with
  | zero => exact ⟨0, rfl⟩
  | succ t ih =>
      obtain ⟨s, hs⟩ := ih
      exact ⟨9 * s + 1, by rw [pow_succ, hs]; ring⟩

/-- Uniqueness of the 2-adic exponent in a factorization with odd
cofactor. -/
theorem pow_mul_odd_inj {a j U u : ℕ} (hU : Odd U) (hu : Odd u)
    (h : 2 ^ a * U = 2 ^ j * u) : a = j := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · obtain ⟨d, hd⟩ : ∃ d : ℕ, j = a + (d + 1) := ⟨j - a - 1, by omega⟩
    rw [hd, pow_add] at h
    have hcancel : U = 2 ^ (d + 1) * u := by
      have hpos : 0 < 2 ^ a := by positivity
      apply Nat.mul_left_cancel hpos
      rw [h]
      ring
    have hevenU : Even U := ⟨2 ^ d * u, by rw [hcancel, pow_succ]; ring⟩
    exact Nat.not_even_iff_odd.mpr hU hevenU
  · obtain ⟨d, hd⟩ : ∃ d : ℕ, a = j + (d + 1) := ⟨a - j - 1, by omega⟩
    rw [hd, pow_add] at h
    have hcancel : 2 ^ (d + 1) * U = u := by
      have hpos : 0 < 2 ^ j := by positivity
      apply Nat.mul_left_cancel hpos
      rw [← h]
      ring
    have hevenU : Even u := ⟨2 ^ d * U, by rw [← hcancel, pow_succ]; ring⟩
    exact Nat.not_even_iff_odd.mpr hu hevenU

/-- Extraction: if `X * (2 * uB) = 2^j * u` with `uB, u` odd and
`j >= 1`, then `X = 2^(j-1) * uA` with `uA` odd. -/
theorem extract_pow_pred {X j uB u : ℕ} (huB : Odd uB) (hu : Odd u)
    (hj : 1 ≤ j) (h : X * (2 * uB) = 2 ^ j * u) :
    ∃ uA : ℕ, Odd uA ∧ X = 2 ^ (j - 1) * uA := by
  have hXuB : X * uB = 2 ^ (j - 1) * u := by
    have hj' : (2 : ℕ) ^ j = 2 * 2 ^ (j - 1) := by
      conv_lhs => rw [show j = (j - 1) + 1 by omega]
      rw [pow_succ]
      ring
    rw [hj'] at h
    have h2 : 2 * (X * uB) = 2 * (2 ^ (j - 1) * u) := by
      linarith [h]
    exact Nat.mul_left_cancel (by norm_num) h2
  have hdvd : 2 ^ (j - 1) ∣ X * uB := ⟨u, hXuB⟩
  have hcop : Nat.Coprime (2 ^ (j - 1)) uB := by
    apply Nat.Coprime.pow_left
    rw [Nat.coprime_two_left]
    exact huB
  obtain ⟨uA, huA⟩ := hcop.dvd_of_dvd_mul_right hdvd
  refine ⟨uA, ?_, huA⟩
  have hprod : uA * uB = u := by
    rw [huA] at hXuB
    have hpos : 0 < 2 ^ (j - 1) := by positivity
    apply Nat.mul_left_cancel hpos
    rw [← hXuB]
    ring
  by_contra hnot
  have heven : Even uA := Nat.not_odd_iff_even.mp hnot
  obtain ⟨t, ht⟩ := heven
  have hevenU : Even u := ⟨t * uB, by rw [← hprod, ht]; ring⟩
  exact Nat.not_even_iff_odd.mpr hu hevenU

/-- LTE bound (delegate (c)), factorization form: if
`3^d - 1 = 2^j * u` with `u` odd and `d >= 1`, then
`2^j <= 4 * d` (i.e. `v2 (3^d - 1) <= 2 + log2 d`). -/
theorem two_pow_v2_three_pow_sub_one_le :
    ∀ d : ℕ, 1 ≤ d → ∀ j u : ℕ, Odd u → 3 ^ d - 1 = 2 ^ j * u →
      2 ^ j ≤ 4 * d := by
  intro d
  induction' d using Nat.strong_induction_on with d ih
  intro hd j u hu h
  by_cases hodd : Odd d
  · -- d odd: 3^d - 1 = 2 * odd, so j = 1
    obtain ⟨t, ht⟩ := hodd
    obtain ⟨s, hs⟩ := nine_pow_eq t
    have h3d : 3 ^ d - 1 = 2 * (12 * s + 1) := by
      have hpow : (3 : ℕ) ^ d = 3 * 9 ^ t := by
        rw [ht, pow_succ, pow_mul]
        norm_num
        ring
      rw [hpow, hs]
      omega
    have hj : j = 1 := by
      have h2 : 2 ^ 1 * (12 * s + 1) = 2 ^ j * u := by
        rw [pow_one, ← h3d, h]
      exact (pow_mul_odd_inj ⟨6 * s, by ring⟩ hu h2).symm
    rw [hj]
    omega
  · -- d even, d = 2 * d1
    have heven : Even d := Nat.not_odd_iff_even.mp hodd
    obtain ⟨d1, hd1⟩ := heven
    have hd2 : d = 2 * d1 := by omega
    have hd1pos : 1 ≤ d1 := by omega
    have hfact : 3 ^ d - 1 = (3 ^ d1 - 1) * (3 ^ d1 + 1) := by
      have hx : (3 : ℕ) ^ d = (3 ^ d1) * (3 ^ d1) := by
        rw [hd1, pow_add]
      have hx1 : 1 ≤ 3 ^ d1 := Nat.one_le_pow _ _ (by norm_num)
      obtain ⟨y, hy⟩ : ∃ y : ℕ, 3 ^ d1 = y + 1 :=
        ⟨3 ^ d1 - 1, by omega⟩
      rw [hx, hy]
      have hring : (y + 1) * (y + 1) = y * (y + 2) + 1 := by ring
      simp only [Nat.add_sub_cancel]
      show (y + 1) * (y + 1) - 1 = y * (y + 2)
      rw [hring, Nat.add_sub_cancel]
    by_cases hodd1 : Odd d1
    · -- d = 2 * odd: 3^d - 1 = 8 * odd, so j = 3
      obtain ⟨t, ht⟩ := hodd1
      obtain ⟨s, hs⟩ := nine_pow_eq t
      have hA : 3 ^ d1 - 1 = 2 * (12 * s + 1) := by
        have hpow : (3 : ℕ) ^ d1 = 3 * 9 ^ t := by
          rw [ht, pow_succ, pow_mul]
          norm_num
          ring
        rw [hpow, hs]
        omega
      have hB : 3 ^ d1 + 1 = 4 * (6 * s + 1) := by
        have hpow : (3 : ℕ) ^ d1 = 3 * 9 ^ t := by
          rw [ht, pow_succ, pow_mul]
          norm_num
          ring
        rw [hpow, hs]
        omega
      have hj : j = 3 := by
        have h8 : 2 ^ 3 * ((12 * s + 1) * (6 * s + 1)) = 2 ^ j * u := by
          rw [← h, hfact, hA, hB]
          ring
        have hU : Odd ((12 * s + 1) * (6 * s + 1)) :=
          Odd.mul ⟨6 * s, by ring⟩ ⟨3 * s, by ring⟩
        exact (pow_mul_odd_inj hU hu h8).symm
      rw [hj]
      omega
    · -- d1 even: v2(3^d1 + 1) = 1, recurse on d1
      have heven1 : Even d1 := Nat.not_odd_iff_even.mp hodd1
      obtain ⟨t, ht⟩ := heven1
      obtain ⟨s, hs⟩ := nine_pow_eq t
      have hB : 3 ^ d1 + 1 = 2 * (4 * s + 1) := by
        have hpow : (3 : ℕ) ^ d1 = 9 ^ t := by
          have ht2 : d1 = 2 * t := by omega
          rw [ht2, pow_mul]
          norm_num
        rw [hpow, hs]
        omega
      have hj : 1 ≤ j := by
        by_contra hj0
        push_neg at hj0
        interval_cases j
        simp at h
        rw [hfact, hB] at h
        have hevenU : Even u :=
          ⟨(3 ^ d1 - 1) * (4 * s + 1), by rw [← h]; ring⟩
        exact Nat.not_even_iff_odd.mpr hu hevenU
      have hextract : (3 ^ d1 - 1) * (2 * (4 * s + 1)) = 2 ^ j * u := by
        rw [← h, hfact, hB]
      obtain ⟨uA, huA, hA⟩ :=
        extract_pow_pred ⟨2 * s, by ring⟩ hu hj hextract
      have hih := ih d1 (by omega) hd1pos (j - 1) uA huA hA
      have hj' : (2 : ℕ) ^ j = 2 * 2 ^ (j - 1) := by
        conv_lhs => rw [show j = (j - 1) + 1 by omega]
        rw [pow_succ]
        ring
      rw [hj']
      omega

#print axioms Zsq_eq_div
#print axioms Zsq_pairStep_le
#print axioms branchA_values
#print axioms branchA_two_odd
#print axioms v2_drop_two
#print axioms two_pow_v2_three_pow_sub_one_le

end CollatzConjecture.PairWalkBranch
