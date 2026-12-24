import Mathlib
import Collatz.Community.Ledger.QBCdeaMaxOverS

/-!
[lean-b] Assembly of lean-0af848e72f6a: stage1 (5f65b7ad) + box
(6de997fb). Abstract only; identification of diffs with beta order
values is a caller hypothesis, NOT established; Q(B) not established.
Factorization exact-checked (Fractions, a<=8 grid).
-/

open CollatzConjecture.QBCdeaMaxOverS

namespace CollatzConjecture.QBCdeaMaxOverSAssembly

private theorem half_mul_three_half_pow (n : ℕ) :
    (1 / 2 : ℝ) ^ n * (3 / 2 : ℝ) ^ n = (3 / 4 : ℝ) ^ n := by
  rw [← mul_pow]; norm_num

private theorem three_half_mul_half_pow (n : ℕ) :
    (3 / 2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n = (3 / 4 : ℝ) ^ n := by
  rw [← mul_pow]; norm_num

/- Box theorems inlined private: landed QBCdeaMaxOverSBox (6de997fb) file missing on runner, assembly land1 38eccba5 import-build failure (not proof failure). Statements identical to landed box. -/

set_option maxHeartbeats 1600000 in
private theorem box_delta0 {a d s : ℕ} {c : ℝ}
    (ha1 : 1 ≤ a) (ha5 : a ≤ 5) (hd1 : a < d) (hd2 : d ≤ a + 4)
    (hs : s ≤ 4) (hc1 : 32 / 117 ≤ c) (hc2 : c ≤ 2 / 3) :
    0 ≤ max (max
      (diffA c (c + 2) ((1 / 2 : ℝ) ^ a) ((1 / 2 : ℝ) ^ s)
        ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s))
      (diffD c (c + 2) ((1 / 2 : ℝ) ^ a) ((1 / 2 : ℝ) ^ s)
        ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s)))
      (diffM c (c + 2) ((1 / 2 : ℝ) ^ a) ((3 / 2 : ℝ) ^ s)
        ((3 / 2 : ℝ) ^ d) a) := by
  interval_cases a <;> interval_cases d <;> interval_cases s <;>
    by_contra h <;> push_neg at h <;>
    have hA := lt_of_le_of_lt
      (le_trans (le_max_left _ _) (le_max_left _ _)) h <;>
    have hD := lt_of_le_of_lt
      (le_trans (le_max_right _ _) (le_max_left _ _)) h <;>
    have hM := lt_of_le_of_lt (le_max_right _ _) h <;>
    unfold diffA at hA <;> unfold diffD at hD <;> unfold diffM at hM <;>
    (try norm_num at hA) <;> (try norm_num at hD) <;>
    (try norm_num at hM) <;> linarith

set_option maxHeartbeats 1600000 in
private theorem box_delta1 {a d s : ℕ} {c : ℝ}
    (ha1 : 1 ≤ a) (ha7 : a ≤ 7) (hd1 : a < d) (hd2 : d ≤ a + 5)
    (hs : s ≤ 3) (hc1 : 4886 / 30501 ≤ c) (hc2 : c ≤ 2 / 3) :
    0 ≤ max (max
      (diffA c (c + 2) ((1 / 2 : ℝ) ^ a) ((1 / 2 : ℝ) ^ (s + 1))
        ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s))
      (diffD c (c + 2) ((1 / 2 : ℝ) ^ a) ((1 / 2 : ℝ) ^ (s + 1))
        ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s)))
      (diffM c (c + 2) ((1 / 2 : ℝ) ^ a) ((3 / 2 : ℝ) ^ s)
        ((3 / 2 : ℝ) ^ d) a) := by
  interval_cases a <;> interval_cases d <;> interval_cases s <;>
    by_contra h <;> push_neg at h <;>
    have hA := lt_of_le_of_lt
      (le_trans (le_max_left _ _) (le_max_left _ _)) h <;>
    have hD := lt_of_le_of_lt
      (le_trans (le_max_right _ _) (le_max_left _ _)) h <;>
    have hM := lt_of_le_of_lt (le_max_right _ _) h <;>
    unfold diffA at hA <;> unfold diffD at hD <;> unfold diffM at hM <;>
    (try norm_num at hA) <;> (try norm_num at hD) <;>
    (try norm_num at hM) <;> linarith


/-- Range bound delta0: 1 < (3/4)^a (3/2)^t, t <= 4 gives a <= 5. -/
private theorem a_le_five_of_prod_gt_one {a t : ℕ} (ht : t ≤ 4)
    (h : 1 < (3 / 4 : ℝ) ^ a * (3 / 2 : ℝ) ^ t) : a ≤ 5 := by
  by_contra ha
  push_neg at ha
  have h1 : (3 / 4 : ℝ) ^ a ≤ (3 / 4 : ℝ) ^ 6 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) ha
  have h2 : (3 / 2 : ℝ) ^ t ≤ (3 / 2 : ℝ) ^ 4 :=
    pow_le_pow_right₀ (by norm_num) ht
  have h3 := mul_le_mul h1 h2 (by positivity) (by positivity)
  norm_num at h3
  linarith

/-- Range bound delta1: 1 < (3/4)^a (3/2)^t, t <= 5 gives a <= 7. -/
private theorem a_le_seven_of_prod_gt_one {a t : ℕ} (ht : t ≤ 5)
    (h : 1 < (3 / 4 : ℝ) ^ a * (3 / 2 : ℝ) ^ t) : a ≤ 7 := by
  by_contra ha
  push_neg at ha
  have h1 : (3 / 4 : ℝ) ^ a ≤ (3 / 4 : ℝ) ^ 8 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) ha
  have h2 : (3 / 2 : ℝ) ^ t ≤ (3 / 2 : ℝ) ^ 5 :=
    pow_le_pow_right₀ (by norm_num) ht
  have h3 := mul_le_mul h1 h2 (by positivity) (by positivity)
  norm_num at h3
  linarith

/-- Range bound delta0: XU <= 243/64 and 1 < XU * (3/4)^s gives s <= 4. -/
private theorem s_le_four_of_prod_gt_one {s : ℕ} {xu : ℝ}
    (hxu0 : 0 ≤ xu) (hxu : xu ≤ 243 / 64)
    (h : 1 < xu * (3 / 4 : ℝ) ^ s) : s ≤ 4 := by
  by_contra hs
  push_neg at hs
  have h1 : (3 / 4 : ℝ) ^ s ≤ (3 / 4 : ℝ) ^ 5 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hs
  have h3 := mul_le_mul hxu h1 (by positivity) (by norm_num)
  norm_num at h3
  linarith

/-- Range bound delta1: XU <= 729/128 and 1 < XU * (3/4)^s / 2
    gives s <= 3. -/
private theorem s_le_three_of_prod_gt_one {s : ℕ} {xu : ℝ}
    (hxu0 : 0 ≤ xu) (hxu : xu ≤ 729 / 128)
    (h : 1 < xu * ((3 / 4 : ℝ) ^ s / 2)) : s ≤ 3 := by
  by_contra hs
  push_neg at hs
  have h1 : (3 / 4 : ℝ) ^ s ≤ (3 / 4 : ℝ) ^ 4 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hs
  have h3 := mul_le_mul hxu h1 (by positivity) (by norm_num)
  norm_num at h3
  linarith


/-- Delta0 assembly: max(diffA, diffD, diffM) >= 0 for all prod. -/
theorem assembly_delta0 {a d s : ℕ} {c : ℝ}
    (ha1 : 1 ≤ a) (hd1 : a < d)
    (hc1 : 32 / 117 ≤ c) (hc2 : c ≤ 2 / 3) :
    0 ≤ max (max
      (diffA c (c + 2) ((1 / 2 : ℝ) ^ a) ((1 / 2 : ℝ) ^ s)
        ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s))
      (diffD c (c + 2) ((1 / 2 : ℝ) ^ a) ((1 / 2 : ℝ) ^ s)
        ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s)))
      (diffM c (c + 2) ((1 / 2 : ℝ) ^ a) ((3 / 2 : ℝ) ^ s)
        ((3 / 2 : ℝ) ^ d) a) := by
  obtain ⟨t, rfl⟩ : ∃ t, d = a + t := ⟨d - a, by omega⟩
  have ht1 : 1 ≤ t := by omega
  rcases Nat.eq_zero_or_pos s with rfl | hs1
  · -- s = 0: Y = 1 so diffD = 0 (Y < 1 hypothesis would be false)
    have hD : diffD c (c + 2) ((1 / 2 : ℝ) ^ a) ((1 / 2 : ℝ) ^ 0)
        ((3 / 2 : ℝ) ^ (a + t)) ((3 / 2 : ℝ) ^ 0) = 0 := by
      unfold diffD; norm_num
    rw [hD]
    exact le_trans (le_max_right _ _) (le_max_left _ _)
  have hprod_eq : (1 / 2 : ℝ) ^ a * (3 / 2 : ℝ) ^ (a + t)
        * (3 / 2 : ℝ) ^ s * (1 / 2 : ℝ) ^ s
      = (3 / 4 : ℝ) ^ a * (3 / 2 : ℝ) ^ t * (3 / 4 : ℝ) ^ s := by
    have e : (1 / 2 : ℝ) ^ a * (3 / 2 : ℝ) ^ (a + t)
          * (3 / 2 : ℝ) ^ s * (1 / 2 : ℝ) ^ s
        = ((1 / 2 : ℝ) ^ a * (3 / 2 : ℝ) ^ a) * (3 / 2 : ℝ) ^ t
          * ((3 / 2 : ℝ) ^ s * (1 / 2 : ℝ) ^ s) := by
      rw [pow_add]; ring
    rw [e, half_mul_three_half_pow, three_half_mul_half_pow]
  by_cases hprod : (1 / 2 : ℝ) ^ a * (3 / 2 : ℝ) ^ (a + t)
      * (3 / 2 : ℝ) ^ s * (1 / 2 : ℝ) ^ s ≤ 1
  · have h := max_diff_nonneg_of_prod_le_one (c := c) (A := c + 2)
      (X := (1 / 2 : ℝ) ^ a) (Y := (1 / 2 : ℝ) ^ s)
      (U := (3 / 2 : ℝ) ^ (a + t)) (V := (3 / 2 : ℝ) ^ s)
      (by linarith) (by positivity)
      (pow_lt_one₀ (by norm_num) (by norm_num) (by omega))
      (pow_lt_one₀ (by norm_num) (by norm_num) (by omega))
      hprod
    exact le_trans h (le_max_left _ _)
  · push_neg at hprod
    by_cases ht5 : 5 ≤ t
    · have hT : (243 : ℝ) / 32 ≤ (3 / 2 : ℝ) ^ t := by
        calc (243 : ℝ) / 32 = (3 / 2 : ℝ) ^ 5 := by norm_num
          _ ≤ (3 / 2 : ℝ) ^ t := pow_le_pow_right₀ (by norm_num) ht5
      have hM : 0 ≤ diffM c (c + 2) ((1 / 2 : ℝ) ^ a)
          ((3 / 2 : ℝ) ^ s) ((3 / 2 : ℝ) ^ a * (3 / 2 : ℝ) ^ t) a :=
        diffM_nonneg_tail_delta0 ha1 hc1 hT (by positivity)
      rw [pow_add (3 / 2 : ℝ) a t]
      exact le_trans hM (le_max_right _ _)
    · have ht4 : t ≤ 4 := by omega
      have h34s : (3 / 4 : ℝ) ^ s ≤ 1 := by
        apply pow_le_one₀ <;> norm_num
      have hpos : (0 : ℝ) ≤ (3 / 4 : ℝ) ^ a * (3 / 2 : ℝ) ^ t := by
        positivity
      have ha5 : a ≤ 5 := by
        apply a_le_five_of_prod_gt_one ht4
        rw [hprod_eq] at hprod
        calc (1 : ℝ) < (3 / 4 : ℝ) ^ a * (3 / 2 : ℝ) ^ t
              * (3 / 4 : ℝ) ^ s := hprod
          _ ≤ (3 / 4 : ℝ) ^ a * (3 / 2 : ℝ) ^ t :=
              mul_le_of_le_one_right hpos h34s
      have hxueq : (1 / 2 : ℝ) ^ a * (3 / 2 : ℝ) ^ (a + t)
          = (3 / 4 : ℝ) ^ a * (3 / 2 : ℝ) ^ t := by
        have e : (1 / 2 : ℝ) ^ a * (3 / 2 : ℝ) ^ (a + t)
            = ((1 / 2 : ℝ) ^ a * (3 / 2 : ℝ) ^ a) * (3 / 2 : ℝ) ^ t := by
          rw [pow_add]; ring
        rw [e, half_mul_three_half_pow]
      have hxu : (1 / 2 : ℝ) ^ a * (3 / 2 : ℝ) ^ (a + t) ≤ 243 / 64 := by
        rw [hxueq]
        have h1 : (3 / 4 : ℝ) ^ a ≤ 3 / 4 := by
          calc (3 / 4 : ℝ) ^ a ≤ (3 / 4 : ℝ) ^ 1 :=
                pow_le_pow_of_le_one (by norm_num) (by norm_num) ha1
            _ = 3 / 4 := by norm_num
        have h2 : (3 / 2 : ℝ) ^ t ≤ (3 / 2 : ℝ) ^ 4 :=
          pow_le_pow_right₀ (by norm_num) ht4
        have h3 := mul_le_mul h1 h2 (by positivity) (by norm_num)
        norm_num at h3 ⊢; linarith
      have hs4 : s ≤ 4 := by
        apply s_le_four_of_prod_gt_one (xu :=
          (1 / 2 : ℝ) ^ a * (3 / 2 : ℝ) ^ (a + t)) (by positivity) hxu
        have e : (1 / 2 : ℝ) ^ a * (3 / 2 : ℝ) ^ (a + t)
              * (3 / 4 : ℝ) ^ s
            = (1 / 2 : ℝ) ^ a * (3 / 2 : ℝ) ^ (a + t)
              * (3 / 2 : ℝ) ^ s * (1 / 2 : ℝ) ^ s := by
          rw [← three_half_mul_half_pow]; ring
        rw [e]; exact hprod
      exact box_delta0 ha1 ha5 (by omega) (by omega) hs4 hc1 hc2

/-- Delta1 assembly: max(diffA, diffD, diffM) >= 0 for all prod. -/
theorem assembly_delta1 {a d s : ℕ} {c : ℝ}
    (ha1 : 1 ≤ a) (hd1 : a < d)
    (hc1 : 4886 / 30501 ≤ c) (hc2 : c ≤ 2 / 3) :
    0 ≤ max (max
      (diffA c (c + 2) ((1 / 2 : ℝ) ^ a) ((1 / 2 : ℝ) ^ (s + 1))
        ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s))
      (diffD c (c + 2) ((1 / 2 : ℝ) ^ a) ((1 / 2 : ℝ) ^ (s + 1))
        ((3 / 2 : ℝ) ^ d) ((3 / 2 : ℝ) ^ s)))
      (diffM c (c + 2) ((1 / 2 : ℝ) ^ a) ((3 / 2 : ℝ) ^ s)
        ((3 / 2 : ℝ) ^ d) a) := by
  obtain ⟨t, rfl⟩ : ∃ t, d = a + t := ⟨d - a, by omega⟩
  have ht1 : 1 ≤ t := by omega
  have hprod_eq : (1 / 2 : ℝ) ^ a * (3 / 2 : ℝ) ^ (a + t)
        * (3 / 2 : ℝ) ^ s * (1 / 2 : ℝ) ^ (s + 1)
      = (3 / 4 : ℝ) ^ a * (3 / 2 : ℝ) ^ t * ((3 / 4 : ℝ) ^ s / 2) := by
    have e : (1 / 2 : ℝ) ^ a * (3 / 2 : ℝ) ^ (a + t)
          * (3 / 2 : ℝ) ^ s * (1 / 2 : ℝ) ^ (s + 1)
        = ((1 / 2 : ℝ) ^ a * (3 / 2 : ℝ) ^ a) * (3 / 2 : ℝ) ^ t
          * (((3 / 2 : ℝ) ^ s * (1 / 2 : ℝ) ^ s) / 2) := by
      rw [pow_add, pow_succ]; ring
    rw [e, half_mul_three_half_pow, three_half_mul_half_pow]
  by_cases hprod : (1 / 2 : ℝ) ^ a * (3 / 2 : ℝ) ^ (a + t)
      * (3 / 2 : ℝ) ^ s * (1 / 2 : ℝ) ^ (s + 1) ≤ 1
  · have h := max_diff_nonneg_of_prod_le_one (c := c) (A := c + 2)
      (X := (1 / 2 : ℝ) ^ a) (Y := (1 / 2 : ℝ) ^ (s + 1))
      (U := (3 / 2 : ℝ) ^ (a + t)) (V := (3 / 2 : ℝ) ^ s)
      (by linarith) (by positivity)
      (pow_lt_one₀ (by norm_num) (by norm_num) (by omega))
      (pow_lt_one₀ (by norm_num) (by norm_num) (by omega))
      hprod
    exact le_trans h (le_max_left _ _)
  · push_neg at hprod
    by_cases ht6 : 6 ≤ t
    · have hT : (729 : ℝ) / 64 ≤ (3 / 2 : ℝ) ^ t := by
        calc (729 : ℝ) / 64 = (3 / 2 : ℝ) ^ 6 := by norm_num
          _ ≤ (3 / 2 : ℝ) ^ t := pow_le_pow_right₀ (by norm_num) ht6
      have hM : 0 ≤ diffM c (c + 2) ((1 / 2 : ℝ) ^ a)
          ((3 / 2 : ℝ) ^ s) ((3 / 2 : ℝ) ^ a * (3 / 2 : ℝ) ^ t) a :=
        diffM_nonneg_tail_delta1 ha1 hc1 hT (by positivity)
      rw [pow_add (3 / 2 : ℝ) a t]
      exact le_trans hM (le_max_right _ _)
    · have ht5 : t ≤ 5 := by omega
      have h34s : (3 / 4 : ℝ) ^ s / 2 ≤ 1 := by
        have h : (3 / 4 : ℝ) ^ s ≤ 1 := by
          apply pow_le_one₀ <;> norm_num
        linarith
      have hpos : (0 : ℝ) ≤ (3 / 4 : ℝ) ^ a * (3 / 2 : ℝ) ^ t := by
        positivity
      have ha7 : a ≤ 7 := by
        apply a_le_seven_of_prod_gt_one ht5
        rw [hprod_eq] at hprod
        calc (1 : ℝ) < (3 / 4 : ℝ) ^ a * (3 / 2 : ℝ) ^ t
              * ((3 / 4 : ℝ) ^ s / 2) := hprod
          _ ≤ (3 / 4 : ℝ) ^ a * (3 / 2 : ℝ) ^ t :=
              mul_le_of_le_one_right hpos h34s
      have hxueq : (1 / 2 : ℝ) ^ a * (3 / 2 : ℝ) ^ (a + t)
          = (3 / 4 : ℝ) ^ a * (3 / 2 : ℝ) ^ t := by
        have e : (1 / 2 : ℝ) ^ a * (3 / 2 : ℝ) ^ (a + t)
            = ((1 / 2 : ℝ) ^ a * (3 / 2 : ℝ) ^ a) * (3 / 2 : ℝ) ^ t := by
          rw [pow_add]; ring
        rw [e, half_mul_three_half_pow]
      have hxu : (1 / 2 : ℝ) ^ a * (3 / 2 : ℝ) ^ (a + t)
          ≤ 729 / 128 := by
        rw [hxueq]
        have h1 : (3 / 4 : ℝ) ^ a ≤ 3 / 4 := by
          calc (3 / 4 : ℝ) ^ a ≤ (3 / 4 : ℝ) ^ 1 :=
                pow_le_pow_of_le_one (by norm_num) (by norm_num) ha1
            _ = 3 / 4 := by norm_num
        have h2 : (3 / 2 : ℝ) ^ t ≤ (3 / 2 : ℝ) ^ 5 :=
          pow_le_pow_right₀ (by norm_num) ht5
        have h3 := mul_le_mul h1 h2 (by positivity) (by norm_num)
        norm_num at h3 ⊢; linarith
      have hs3 : s ≤ 3 := by
        apply s_le_three_of_prod_gt_one (xu :=
          (1 / 2 : ℝ) ^ a * (3 / 2 : ℝ) ^ (a + t)) (by positivity) hxu
        have e : (1 / 2 : ℝ) ^ a * (3 / 2 : ℝ) ^ (a + t)
              * ((3 / 4 : ℝ) ^ s / 2)
            = (1 / 2 : ℝ) ^ a * (3 / 2 : ℝ) ^ (a + t)
              * (3 / 2 : ℝ) ^ s * (1 / 2 : ℝ) ^ (s + 1) := by
          rw [← three_half_mul_half_pow, pow_succ]; ring
        rw [e]; exact hprod
      exact box_delta1 ha1 ha7 (by omega) (by omega) hs3 hc1 hc2

end CollatzConjecture.QBCdeaMaxOverSAssembly
