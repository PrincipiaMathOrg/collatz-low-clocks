import Mathlib
import Collatz.Community.Ledger.CdeaGapAffineEndpoints

/-! [lean-c] Stage15 for lean-febf58d527c2: finite leaves
delta=4 t=0..10: max(DA,DD,DM)>=0 on [thr,2] for
17 product>1 box tuples (exact breakpoint partition,
affine endpoint lemma). 3-gap subsystem only; full delta=4..9
components / winning-set equality NOT established. -/
namespace CollatzConjecture.CdeaGap

theorem max3_nonneg_delta4_s0_a1_t8 {c : ℝ} (hc1 : (1193954 : ℝ) / 66903183 ≤ c) (hc2 : c ≤ 2) :
    0 ≤ max (gapA ((1/2 : ℝ)^1) ((1/2)^4) ((3/2)^9) ((3/2)^0) c) (max (gapD ((1/2 : ℝ)^1) ((1/2)^4) ((3/2)^9) ((3/2)^0) c) (gapM ((1/2 : ℝ)^1) ((3/2)^9) ((3/2)^0) ((3/2)^1) c)) := by
  rcases le_or_gt c ((2 : ℝ) / 61) with h1 | h1
  ·
    apply le_trans _ (le_trans (le_max_right _ _) (le_max_right _ _))
    have h := affine_nonneg_of_endpoints (p := (19171 : ℝ) / 512) (q := (0 : ℝ))
      (clo := (1193954 : ℝ) / 66903183) (chi := (2 : ℝ) / 61) (by norm_num) (by norm_num)
      hc1 h1 (by norm_num)
    have heq : gapM ((1/2 : ℝ)^1) ((3/2)^9) ((3/2)^0) ((3/2)^1) c = (19171 : ℝ) / 512 * c + (0 : ℝ) := by
      rw [gapM_affine]; ring
    rw [heq]; exact h
  ·
    apply le_trans _ (le_trans (le_max_right _ _) (le_max_right _ _))
    have h := affine_nonneg_of_endpoints (p := (19171 : ℝ) / 512) (q := (0 : ℝ))
      (clo := (2 : ℝ) / 61) (chi := (2 : ℝ)) (by norm_num) (by norm_num)
      (le_of_lt h1) hc2 (by norm_num)
    have heq : gapM ((1/2 : ℝ)^1) ((3/2)^9) ((3/2)^0) ((3/2)^1) c = (19171 : ℝ) / 512 * c + (0 : ℝ) := by
      rw [gapM_affine]; ring
    rw [heq]; exact h

theorem max3_nonneg_delta4_s0_a1_t9 {c : ℝ} (hc1 : (1193954 : ℝ) / 66903183 ≤ c) (hc2 : c ≤ 2) :
    0 ≤ max (gapA ((1/2 : ℝ)^1) ((1/2)^4) ((3/2)^10) ((3/2)^0) c) (max (gapD ((1/2 : ℝ)^1) ((1/2)^4) ((3/2)^10) ((3/2)^0) c) (gapM ((1/2 : ℝ)^1) ((3/2)^10) ((3/2)^0) ((3/2)^1) c)) := by
  rcases le_or_gt c ((2 : ℝ) / 61) with h1 | h1
  ·
    apply le_trans _ (le_trans (le_max_right _ _) (le_max_right _ _))
    have h := affine_nonneg_of_endpoints (p := (58025 : ℝ) / 1024) (q := (0 : ℝ))
      (clo := (1193954 : ℝ) / 66903183) (chi := (2 : ℝ) / 61) (by norm_num) (by norm_num)
      hc1 h1 (by norm_num)
    have heq : gapM ((1/2 : ℝ)^1) ((3/2)^10) ((3/2)^0) ((3/2)^1) c = (58025 : ℝ) / 1024 * c + (0 : ℝ) := by
      rw [gapM_affine]; ring
    rw [heq]; exact h
  ·
    apply le_trans _ (le_trans (le_max_right _ _) (le_max_right _ _))
    have h := affine_nonneg_of_endpoints (p := (58025 : ℝ) / 1024) (q := (0 : ℝ))
      (clo := (2 : ℝ) / 61) (chi := (2 : ℝ)) (by norm_num) (by norm_num)
      (le_of_lt h1) hc2 (by norm_num)
    have heq : gapM ((1/2 : ℝ)^1) ((3/2)^10) ((3/2)^0) ((3/2)^1) c = (58025 : ℝ) / 1024 * c + (0 : ℝ) := by
      rw [gapM_affine]; ring
    rw [heq]; exact h

theorem max3_nonneg_delta4_s0_a2_t9 {c : ℝ} (hc1 : (1193954 : ℝ) / 66903183 ≤ c) (hc2 : c ≤ 2) :
    0 ≤ max (gapA ((1/2 : ℝ)^2) ((1/2)^4) ((3/2)^11) ((3/2)^0) c) (max (gapD ((1/2 : ℝ)^2) ((1/2)^4) ((3/2)^11) ((3/2)^0) c) (gapM ((1/2 : ℝ)^2) ((3/2)^11) ((3/2)^0) ((3/2)^2) c)) := by
  rcases le_or_gt c ((2 : ℝ) / 41) with h1 | h1
  ·
    apply le_trans _ (le_trans (le_max_right _ _) (le_max_right _ _))
    have h := affine_nonneg_of_endpoints (p := (523249 : ℝ) / 4096) (q := (-1 : ℝ))
      (clo := (1193954 : ℝ) / 66903183) (chi := (2 : ℝ) / 41) (by norm_num) (by norm_num)
      hc1 h1 (by norm_num)
    have heq : gapM ((1/2 : ℝ)^2) ((3/2)^11) ((3/2)^0) ((3/2)^2) c = (523249 : ℝ) / 4096 * c + (-1 : ℝ) := by
      rw [gapM_affine]; ring
    rw [heq]; exact h
  ·
    apply le_trans _ (le_trans (le_max_right _ _) (le_max_right _ _))
    have h := affine_nonneg_of_endpoints (p := (523249 : ℝ) / 4096) (q := (-1 : ℝ))
      (clo := (2 : ℝ) / 41) (chi := (2 : ℝ)) (by norm_num) (by norm_num)
      (le_of_lt h1) hc2 (by norm_num)
    have heq : gapM ((1/2 : ℝ)^2) ((3/2)^11) ((3/2)^0) ((3/2)^2) c = (523249 : ℝ) / 4096 * c + (-1 : ℝ) := by
      rw [gapM_affine]; ring
    rw [heq]; exact h

theorem max3_nonneg_delta4_s0_a3_t9 {c : ℝ} (hc1 : (1193954 : ℝ) / 66903183 ≤ c) (hc2 : c ≤ 2) :
    0 ≤ max (gapA ((1/2 : ℝ)^3) ((1/2)^4) ((3/2)^12) ((3/2)^0) c) (max (gapD ((1/2 : ℝ)^3) ((1/2)^4) ((3/2)^12) ((3/2)^0) c) (gapM ((1/2 : ℝ)^3) ((3/2)^12) ((3/2)^0) ((3/2)^3) c)) := by
  rcases le_or_gt c ((1216512 : ℝ) / 66364559) with h1 | h1
  ·
    apply le_trans _ (le_trans (le_max_left _ _) (le_max_right _ _))
    have h := affine_nonneg_of_endpoints (p := (-7695135 : ℝ) / 262144) (q := (105 : ℝ) / 64)
      (clo := (1193954 : ℝ) / 66903183) (chi := (1216512 : ℝ) / 66364559) (by norm_num) (by norm_num)
      hc1 h1 (by norm_num)
    have heq : gapD ((1/2 : ℝ)^3) ((1/2)^4) ((3/2)^12) ((3/2)^0) c = (-7695135 : ℝ) / 262144 * c + (105 : ℝ) / 64 := by
      rw [gapD_affine]; ring
    rw [heq]; exact h
  ·
    rcases le_or_gt c ((14 : ℝ) / 247) with h2 | h2
    ·
      apply le_trans _ (le_trans (le_max_right _ _) (le_max_right _ _))
      have h := affine_nonneg_of_endpoints (p := (3666839 : ℝ) / 16384) (q := (-3 : ℝ))
        (clo := (1216512 : ℝ) / 66364559) (chi := (14 : ℝ) / 247) (by norm_num) (by norm_num)
        (le_of_lt h1) h2 (by norm_num)
      have heq : gapM ((1/2 : ℝ)^3) ((3/2)^12) ((3/2)^0) ((3/2)^3) c = (3666839 : ℝ) / 16384 * c + (-3 : ℝ) := by
        rw [gapM_affine]; ring
      rw [heq]; exact h
    ·
      apply le_trans _ (le_trans (le_max_right _ _) (le_max_right _ _))
      have h := affine_nonneg_of_endpoints (p := (3666839 : ℝ) / 16384) (q := (-3 : ℝ))
        (clo := (14 : ℝ) / 247) (chi := (2 : ℝ)) (by norm_num) (by norm_num)
        (le_of_lt h2) hc2 (by norm_num)
      have heq : gapM ((1/2 : ℝ)^3) ((3/2)^12) ((3/2)^0) ((3/2)^3) c = (3666839 : ℝ) / 16384 * c + (-3 : ℝ) := by
        rw [gapM_affine]; ring
      rw [heq]; exact h

theorem max3_nonneg_delta4_s1_a1_t9 {c : ℝ} (hc1 : (1193954 : ℝ) / 66903183 ≤ c) (hc2 : c ≤ 2) :
    0 ≤ max (gapA ((1/2 : ℝ)^1) ((1/2)^5) ((3/2)^10) ((3/2)^1) c) (max (gapD ((1/2 : ℝ)^1) ((1/2)^5) ((3/2)^10) ((3/2)^1) c) (gapM ((1/2 : ℝ)^1) ((3/2)^10) ((3/2)^1) ((3/2)^1) c)) := by
  rcases le_or_gt c ((479222 : ℝ) / 21822863) with h1 | h1
  ·
    apply le_trans _ (le_trans (le_max_right _ _) (le_max_right _ _))
    have h := affine_nonneg_of_endpoints (p := (174075 : ℝ) / 2048) (q := (-1 : ℝ))
      (clo := (1193954 : ℝ) / 66903183) (chi := (479222 : ℝ) / 21822863) (by norm_num) (by norm_num)
      hc1 h1 (by norm_num)
    have heq : gapM ((1/2 : ℝ)^1) ((3/2)^10) ((3/2)^1) ((3/2)^1) c = (174075 : ℝ) / 2048 * c + (-1 : ℝ) := by
      rw [gapM_affine]; ring
    rw [heq]; exact h
  ·
    apply le_trans _ (le_trans (le_max_right _ _) (le_max_right _ _))
    have h := affine_nonneg_of_endpoints (p := (174075 : ℝ) / 2048) (q := (-1 : ℝ))
      (clo := (479222 : ℝ) / 21822863) (chi := (2 : ℝ)) (by norm_num) (by norm_num)
      (le_of_lt h1) hc2 (by norm_num)
    have heq : gapM ((1/2 : ℝ)^1) ((3/2)^10) ((3/2)^1) ((3/2)^1) c = (174075 : ℝ) / 2048 * c + (-1 : ℝ) := by
      rw [gapM_affine]; ring
    rw [heq]; exact h

theorem max3_nonneg_delta4_s1_a2_t9 {c : ℝ} (hc1 : (1193954 : ℝ) / 66903183 ≤ c) (hc2 : c ≤ 2) :
    0 ≤ max (gapA ((1/2 : ℝ)^2) ((1/2)^5) ((3/2)^11) ((3/2)^1) c) (max (gapD ((1/2 : ℝ)^2) ((1/2)^5) ((3/2)^11) ((3/2)^1) c) (gapM ((1/2 : ℝ)^2) ((3/2)^11) ((3/2)^1) ((3/2)^2) c)) := by
  rcases le_or_gt c ((1230848 : ℝ) / 66357391) with h1 | h1
  ·
    apply le_trans _ (le_trans (le_max_left _ _) (le_max_right _ _))
    have h := affine_nonneg_of_endpoints (p := (-16125487 : ℝ) / 262144) (q := (217 : ℝ) / 128)
      (clo := (1193954 : ℝ) / 66903183) (chi := (1230848 : ℝ) / 66357391) (by norm_num) (by norm_num)
      hc1 h1 (by norm_num)
    have heq : gapD ((1/2 : ℝ)^2) ((1/2)^5) ((3/2)^11) ((3/2)^1) c = (-16125487 : ℝ) / 262144 * c + (217 : ℝ) / 128 := by
      rw [gapD_affine]; ring
    rw [heq]; exact h
  ·
    rcases le_or_gt c ((3684262 : ℝ) / 132103499) with h2 | h2
    ·
      apply le_trans _ (le_trans (le_max_right _ _) (le_max_right _ _))
      have h := affine_nonneg_of_endpoints (p := (1569747 : ℝ) / 8192) (q := (-3 : ℝ))
        (clo := (1230848 : ℝ) / 66357391) (chi := (3684262 : ℝ) / 132103499) (by norm_num) (by norm_num)
        (le_of_lt h1) h2 (by norm_num)
      have heq : gapM ((1/2 : ℝ)^2) ((3/2)^11) ((3/2)^1) ((3/2)^2) c = (1569747 : ℝ) / 8192 * c + (-3 : ℝ) := by
        rw [gapM_affine]; ring
      rw [heq]; exact h
    ·
      apply le_trans _ (le_trans (le_max_right _ _) (le_max_right _ _))
      have h := affine_nonneg_of_endpoints (p := (1569747 : ℝ) / 8192) (q := (-3 : ℝ))
        (clo := (3684262 : ℝ) / 132103499) (chi := (2 : ℝ)) (by norm_num) (by norm_num)
        (le_of_lt h2) hc2 (by norm_num)
      have heq : gapM ((1/2 : ℝ)^2) ((3/2)^11) ((3/2)^1) ((3/2)^2) c = (1569747 : ℝ) / 8192 * c + (-3 : ℝ) := by
        rw [gapM_affine]; ring
      rw [heq]; exact h

theorem max3_nonneg_delta4_s2_a1_t9 {c : ℝ} (hc1 : (1193954 : ℝ) / 66903183 ≤ c) (hc2 : c ≤ 2) :
    0 ≤ max (gapA ((1/2 : ℝ)^1) ((1/2)^6) ((3/2)^10) ((3/2)^2) c) (max (gapD ((1/2 : ℝ)^1) ((1/2)^6) ((3/2)^10) ((3/2)^2) c) (gapM ((1/2 : ℝ)^1) ((3/2)^10) ((3/2)^2) ((3/2)^1) c)) := by
  rcases le_or_gt c ((1235968 : ℝ) / 66354831) with h1 | h1
  ·
    apply le_trans _ (le_max_left _ _)
    have h := affine_nonneg_of_endpoints (p := (66903183 : ℝ) / 524288) (q := (-596977 : ℝ) / 262144)
      (clo := (1193954 : ℝ) / 66903183) (chi := (1235968 : ℝ) / 66354831) (by norm_num) (by norm_num)
      hc1 h1 (by norm_num)
    have heq : gapA ((1/2 : ℝ)^1) ((1/2)^6) ((3/2)^10) ((3/2)^2) c = (66903183 : ℝ) / 524288 * c + (-596977 : ℝ) / 262144 := by
      rw [gapA_affine]; ring
    rw [heq]; exact h
  ·
    apply le_trans _ (le_max_left _ _)
    have h := affine_nonneg_of_endpoints (p := (66903183 : ℝ) / 524288) (q := (-596977 : ℝ) / 262144)
      (clo := (1235968 : ℝ) / 66354831) (chi := (2 : ℝ)) (by norm_num) (by norm_num)
      (le_of_lt h1) hc2 (by norm_num)
    have heq : gapA ((1/2 : ℝ)^1) ((1/2)^6) ((3/2)^10) ((3/2)^2) c = (66903183 : ℝ) / 524288 * c + (-596977 : ℝ) / 262144 := by
      rw [gapA_affine]; ring
    rw [heq]; exact h

theorem max3_nonneg_delta4_s0_a1_t10 {c : ℝ} (hc1 : (1193954 : ℝ) / 66903183 ≤ c) (hc2 : c ≤ 2) :
    0 ≤ max (gapA ((1/2 : ℝ)^1) ((1/2)^4) ((3/2)^11) ((3/2)^0) c) (max (gapD ((1/2 : ℝ)^1) ((1/2)^4) ((3/2)^11) ((3/2)^0) c) (gapM ((1/2 : ℝ)^1) ((3/2)^11) ((3/2)^0) ((3/2)^1) c)) := by
  rcases le_or_gt c ((2 : ℝ) / 61) with h1 | h1
  ·
    apply le_trans _ (le_trans (le_max_right _ _) (le_max_right _ _))
    have h := affine_nonneg_of_endpoints (p := (175099 : ℝ) / 2048) (q := (0 : ℝ))
      (clo := (1193954 : ℝ) / 66903183) (chi := (2 : ℝ) / 61) (by norm_num) (by norm_num)
      hc1 h1 (by norm_num)
    have heq : gapM ((1/2 : ℝ)^1) ((3/2)^11) ((3/2)^0) ((3/2)^1) c = (175099 : ℝ) / 2048 * c + (0 : ℝ) := by
      rw [gapM_affine]; ring
    rw [heq]; exact h
  ·
    apply le_trans _ (le_trans (le_max_right _ _) (le_max_right _ _))
    have h := affine_nonneg_of_endpoints (p := (175099 : ℝ) / 2048) (q := (0 : ℝ))
      (clo := (2 : ℝ) / 61) (chi := (2 : ℝ)) (by norm_num) (by norm_num)
      (le_of_lt h1) hc2 (by norm_num)
    have heq : gapM ((1/2 : ℝ)^1) ((3/2)^11) ((3/2)^0) ((3/2)^1) c = (175099 : ℝ) / 2048 * c + (0 : ℝ) := by
      rw [gapM_affine]; ring
    rw [heq]; exact h

theorem max3_nonneg_delta4_s0_a2_t10 {c : ℝ} (hc1 : (1193954 : ℝ) / 66903183 ≤ c) (hc2 : c ≤ 2) :
    0 ≤ max (gapA ((1/2 : ℝ)^2) ((1/2)^4) ((3/2)^12) ((3/2)^0) c) (max (gapD ((1/2 : ℝ)^2) ((1/2)^4) ((3/2)^12) ((3/2)^0) c) (gapM ((1/2 : ℝ)^2) ((3/2)^12) ((3/2)^0) ((3/2)^2) c)) := by
  rcases le_or_gt c ((2 : ℝ) / 41) with h1 | h1
  ·
    apply le_trans _ (le_trans (le_max_right _ _) (le_max_right _ _))
    have h := affine_nonneg_of_endpoints (p := (1577939 : ℝ) / 8192) (q := (-1 : ℝ))
      (clo := (1193954 : ℝ) / 66903183) (chi := (2 : ℝ) / 41) (by norm_num) (by norm_num)
      hc1 h1 (by norm_num)
    have heq : gapM ((1/2 : ℝ)^2) ((3/2)^12) ((3/2)^0) ((3/2)^2) c = (1577939 : ℝ) / 8192 * c + (-1 : ℝ) := by
      rw [gapM_affine]; ring
    rw [heq]; exact h
  ·
    apply le_trans _ (le_trans (le_max_right _ _) (le_max_right _ _))
    have h := affine_nonneg_of_endpoints (p := (1577939 : ℝ) / 8192) (q := (-1 : ℝ))
      (clo := (2 : ℝ) / 41) (chi := (2 : ℝ)) (by norm_num) (by norm_num)
      (le_of_lt h1) hc2 (by norm_num)
    have heq : gapM ((1/2 : ℝ)^2) ((3/2)^12) ((3/2)^0) ((3/2)^2) c = (1577939 : ℝ) / 8192 * c + (-1 : ℝ) := by
      rw [gapM_affine]; ring
    rw [heq]; exact h

theorem max3_nonneg_delta4_s0_a3_t10 {c : ℝ} (hc1 : (1193954 : ℝ) / 66903183 ≤ c) (hc2 : c ≤ 2) :
    0 ≤ max (gapA ((1/2 : ℝ)^3) ((1/2)^4) ((3/2)^13) ((3/2)^0) c) (max (gapD ((1/2 : ℝ)^3) ((1/2)^4) ((3/2)^13) ((3/2)^0) c) (gapM ((1/2 : ℝ)^3) ((3/2)^13) ((3/2)^0) ((3/2)^3) c)) := by
  rcases le_or_gt c ((14 : ℝ) / 247) with h1 | h1
  ·
    apply le_trans _ (le_trans (le_max_right _ _) (le_max_right _ _))
    have h := affine_nonneg_of_endpoints (p := (11053765 : ℝ) / 32768) (q := (-3 : ℝ))
      (clo := (1193954 : ℝ) / 66903183) (chi := (14 : ℝ) / 247) (by norm_num) (by norm_num)
      hc1 h1 (by norm_num)
    have heq : gapM ((1/2 : ℝ)^3) ((3/2)^13) ((3/2)^0) ((3/2)^3) c = (11053765 : ℝ) / 32768 * c + (-3 : ℝ) := by
      rw [gapM_affine]; ring
    rw [heq]; exact h
  ·
    apply le_trans _ (le_trans (le_max_right _ _) (le_max_right _ _))
    have h := affine_nonneg_of_endpoints (p := (11053765 : ℝ) / 32768) (q := (-3 : ℝ))
      (clo := (14 : ℝ) / 247) (chi := (2 : ℝ)) (by norm_num) (by norm_num)
      (le_of_lt h1) hc2 (by norm_num)
    have heq : gapM ((1/2 : ℝ)^3) ((3/2)^13) ((3/2)^0) ((3/2)^3) c = (11053765 : ℝ) / 32768 * c + (-3 : ℝ) := by
      rw [gapM_affine]; ring
    rw [heq]; exact h

theorem max3_nonneg_delta4_s0_a4_t10 {c : ℝ} (hc1 : (1193954 : ℝ) / 66903183 ≤ c) (hc2 : c ≤ 2) :
    0 ≤ max (gapA ((1/2 : ℝ)^4) ((1/2)^4) ((3/2)^14) ((3/2)^0) c) (max (gapD ((1/2 : ℝ)^4) ((1/2)^4) ((3/2)^14) ((3/2)^0) c) (gapM ((1/2 : ℝ)^4) ((3/2)^14) ((3/2)^0) ((3/2)^4) c)) := by
  rcases le_or_gt c ((2 : ℝ) / 33) with h1 | h1
  ·
    apply le_trans _ (le_trans (le_max_right _ _) (le_max_right _ _))
    have h := affine_nonneg_of_endpoints (p := (71089175 : ℝ) / 131072) (q := (-25 : ℝ) / 4)
      (clo := (1193954 : ℝ) / 66903183) (chi := (2 : ℝ) / 33) (by norm_num) (by norm_num)
      hc1 h1 (by norm_num)
    have heq : gapM ((1/2 : ℝ)^4) ((3/2)^14) ((3/2)^0) ((3/2)^4) c = (71089175 : ℝ) / 131072 * c + (-25 : ℝ) / 4 := by
      rw [gapM_affine]; ring
    rw [heq]; exact h
  ·
    apply le_trans _ (le_trans (le_max_right _ _) (le_max_right _ _))
    have h := affine_nonneg_of_endpoints (p := (71089175 : ℝ) / 131072) (q := (-25 : ℝ) / 4)
      (clo := (2 : ℝ) / 33) (chi := (2 : ℝ)) (by norm_num) (by norm_num)
      (le_of_lt h1) hc2 (by norm_num)
    have heq : gapM ((1/2 : ℝ)^4) ((3/2)^14) ((3/2)^0) ((3/2)^4) c = (71089175 : ℝ) / 131072 * c + (-25 : ℝ) / 4 := by
      rw [gapM_affine]; ring
    rw [heq]; exact h

theorem max3_nonneg_delta4_s1_a1_t10 {c : ℝ} (hc1 : (1193954 : ℝ) / 66903183 ≤ c) (hc2 : c ≤ 2) :
    0 ≤ max (gapA ((1/2 : ℝ)^1) ((1/2)^5) ((3/2)^11) ((3/2)^1) c) (max (gapD ((1/2 : ℝ)^1) ((1/2)^5) ((3/2)^11) ((3/2)^1) c) (gapM ((1/2 : ℝ)^1) ((3/2)^11) ((3/2)^1) ((3/2)^1) c)) := by
  rcases le_or_gt c ((187534 : ℝ) / 9398443) with h1 | h1
  ·
    apply le_trans _ (le_trans (le_max_right _ _) (le_max_right _ _))
    have h := affine_nonneg_of_endpoints (p := (525297 : ℝ) / 4096) (q := (-1 : ℝ))
      (clo := (1193954 : ℝ) / 66903183) (chi := (187534 : ℝ) / 9398443) (by norm_num) (by norm_num)
      hc1 h1 (by norm_num)
    have heq : gapM ((1/2 : ℝ)^1) ((3/2)^11) ((3/2)^1) ((3/2)^1) c = (525297 : ℝ) / 4096 * c + (-1 : ℝ) := by
      rw [gapM_affine]; ring
    rw [heq]; exact h
  ·
    apply le_trans _ (le_trans (le_max_right _ _) (le_max_right _ _))
    have h := affine_nonneg_of_endpoints (p := (525297 : ℝ) / 4096) (q := (-1 : ℝ))
      (clo := (187534 : ℝ) / 9398443) (chi := (2 : ℝ)) (by norm_num) (by norm_num)
      (le_of_lt h1) hc2 (by norm_num)
    have heq : gapM ((1/2 : ℝ)^1) ((3/2)^11) ((3/2)^1) ((3/2)^1) c = (525297 : ℝ) / 4096 * c + (-1 : ℝ) := by
      rw [gapM_affine]; ring
    rw [heq]; exact h

theorem max3_nonneg_delta4_s1_a2_t10 {c : ℝ} (hc1 : (1193954 : ℝ) / 66903183 ≤ c) (hc2 : c ≤ 2) :
    0 ≤ max (gapA ((1/2 : ℝ)^2) ((1/2)^5) ((3/2)^12) ((3/2)^1) c) (max (gapD ((1/2 : ℝ)^2) ((1/2)^5) ((3/2)^12) ((3/2)^1) c) (gapM ((1/2 : ℝ)^2) ((3/2)^12) ((3/2)^1) ((3/2)^2) c)) := by
  rcases le_or_gt c ((10557170 : ℝ) / 397598689) with h1 | h1
  ·
    apply le_trans _ (le_trans (le_max_right _ _) (le_max_right _ _))
    have h := affine_nonneg_of_endpoints (p := (4733817 : ℝ) / 16384) (q := (-3 : ℝ))
      (clo := (1193954 : ℝ) / 66903183) (chi := (10557170 : ℝ) / 397598689) (by norm_num) (by norm_num)
      hc1 h1 (by norm_num)
    have heq : gapM ((1/2 : ℝ)^2) ((3/2)^12) ((3/2)^1) ((3/2)^2) c = (4733817 : ℝ) / 16384 * c + (-3 : ℝ) := by
      rw [gapM_affine]; ring
    rw [heq]; exact h
  ·
    apply le_trans _ (le_trans (le_max_right _ _) (le_max_right _ _))
    have h := affine_nonneg_of_endpoints (p := (4733817 : ℝ) / 16384) (q := (-3 : ℝ))
      (clo := (10557170 : ℝ) / 397598689) (chi := (2 : ℝ)) (by norm_num) (by norm_num)
      (le_of_lt h1) hc2 (by norm_num)
    have heq : gapM ((1/2 : ℝ)^2) ((3/2)^12) ((3/2)^1) ((3/2)^2) c = (4733817 : ℝ) / 16384 * c + (-3 : ℝ) := by
      rw [gapM_affine]; ring
    rw [heq]; exact h

theorem max3_nonneg_delta4_s1_a3_t10 {c : ℝ} (hc1 : (1193954 : ℝ) / 66903183 ≤ c) (hc2 : c ≤ 2) :
    0 ≤ max (gapA ((1/2 : ℝ)^3) ((1/2)^5) ((3/2)^13) ((3/2)^1) c) (max (gapD ((1/2 : ℝ)^3) ((1/2)^5) ((3/2)^13) ((3/2)^1) c) (gapM ((1/2 : ℝ)^3) ((3/2)^13) ((3/2)^1) ((3/2)^3) c)) := by
  rcases le_or_gt c ((14182022 : ℝ) / 479100659) with h1 | h1
  ·
    apply le_trans _ (le_trans (le_max_right _ _) (le_max_right _ _))
    have h := affine_nonneg_of_endpoints (p := (33161295 : ℝ) / 65536) (q := (-25 : ℝ) / 4)
      (clo := (1193954 : ℝ) / 66903183) (chi := (14182022 : ℝ) / 479100659) (by norm_num) (by norm_num)
      hc1 h1 (by norm_num)
    have heq : gapM ((1/2 : ℝ)^3) ((3/2)^13) ((3/2)^1) ((3/2)^3) c = (33161295 : ℝ) / 65536 * c + (-25 : ℝ) / 4 := by
      rw [gapM_affine]; ring
    rw [heq]; exact h
  ·
    apply le_trans _ (le_trans (le_max_right _ _) (le_max_right _ _))
    have h := affine_nonneg_of_endpoints (p := (33161295 : ℝ) / 65536) (q := (-25 : ℝ) / 4)
      (clo := (14182022 : ℝ) / 479100659) (chi := (2 : ℝ)) (by norm_num) (by norm_num)
      (le_of_lt h1) hc2 (by norm_num)
    have heq : gapM ((1/2 : ℝ)^3) ((3/2)^13) ((3/2)^1) ((3/2)^3) c = (33161295 : ℝ) / 65536 * c + (-25 : ℝ) / 4 := by
      rw [gapM_affine]; ring
    rw [heq]; exact h

theorem max3_nonneg_delta4_s2_a1_t10 {c : ℝ} (hc1 : (1193954 : ℝ) / 66903183 ≤ c) (hc2 : c ≤ 2) :
    0 ≤ max (gapA ((1/2 : ℝ)^1) ((1/2)^6) ((3/2)^11) ((3/2)^2) c) (max (gapD ((1/2 : ℝ)^1) ((1/2)^6) ((3/2)^11) ((3/2)^2) c) (gapM ((1/2 : ℝ)^1) ((3/2)^11) ((3/2)^2) ((3/2)^1) c)) := by
  apply le_trans _ (le_trans (le_max_right _ _) (le_max_right _ _))
  have h := affine_nonneg_of_endpoints (p := (1575891 : ℝ) / 8192) (q := (-5 : ℝ) / 2)
    (clo := (1193954 : ℝ) / 66903183) (chi := (2 : ℝ)) (by norm_num) (by norm_num)
    hc1 hc2 (by norm_num)
  have heq : gapM ((1/2 : ℝ)^1) ((3/2)^11) ((3/2)^2) ((3/2)^1) c = (1575891 : ℝ) / 8192 * c + (-5 : ℝ) / 2 := by
    rw [gapM_affine]; ring
  rw [heq]; exact h

theorem max3_nonneg_delta4_s2_a2_t10 {c : ℝ} (hc1 : (1193954 : ℝ) / 66903183 ≤ c) (hc2 : c ≤ 2) :
    0 ≤ max (gapA ((1/2 : ℝ)^2) ((1/2)^6) ((3/2)^12) ((3/2)^2) c) (max (gapD ((1/2 : ℝ)^2) ((1/2)^6) ((3/2)^12) ((3/2)^2) c) (gapM ((1/2 : ℝ)^2) ((3/2)^12) ((3/2)^2) ((3/2)^2) c)) := by
  apply le_trans _ (le_trans (le_max_right _ _) (le_max_right _ _))
  have h := affine_nonneg_of_endpoints (p := (14201451 : ℝ) / 32768) (q := (-6 : ℝ))
    (clo := (1193954 : ℝ) / 66903183) (chi := (2 : ℝ)) (by norm_num) (by norm_num)
    hc1 hc2 (by norm_num)
  have heq : gapM ((1/2 : ℝ)^2) ((3/2)^12) ((3/2)^2) ((3/2)^2) c = (14201451 : ℝ) / 32768 * c + (-6 : ℝ) := by
    rw [gapM_affine]; ring
  rw [heq]; exact h

theorem max3_nonneg_delta4_s3_a1_t10 {c : ℝ} (hc1 : (1193954 : ℝ) / 66903183 ≤ c) (hc2 : c ≤ 2) :
    0 ≤ max (gapA ((1/2 : ℝ)^1) ((1/2)^7) ((3/2)^11) ((3/2)^3) c) (max (gapD ((1/2 : ℝ)^1) ((1/2)^7) ((3/2)^11) ((3/2)^3) c) (gapM ((1/2 : ℝ)^1) ((3/2)^11) ((3/2)^3) ((3/2)^1) c)) := by
  apply le_trans _ (le_max_left _ _)
  have h := affine_nonneg_of_endpoints (p := (1212579207 : ℝ) / 4194304) (q := (-7666553 : ℝ) / 2097152)
    (clo := (1193954 : ℝ) / 66903183) (chi := (2 : ℝ)) (by norm_num) (by norm_num)
    hc1 hc2 (by norm_num)
  have heq : gapA ((1/2 : ℝ)^1) ((1/2)^7) ((3/2)^11) ((3/2)^3) c = (1212579207 : ℝ) / 4194304 * c + (-7666553 : ℝ) / 2097152 := by
    rw [gapA_affine]; ring
  rw [heq]; exact h

end CollatzConjecture.CdeaGap
