import Mathlib
import Collatz.Community.Ledger.CdeaGapLeavesDelta4b

/-! [lean-c] Stage17 for lean-febf58d527c2: finite leaves
delta=5: max(DA,DD,DM)>=0 on [thr,2] for 16
product>1 box tuples (exact breakpoint partition, affine
endpoint lemma). 3-gap subsystem only; full delta=4..9
components / winning-set equality NOT established. -/
namespace CollatzConjecture.CdeaGap

theorem max3_nonneg_delta5_s0_a1_t10 {c : ℝ} (hc1 : (8192 : ℝ) / 949221 ≤ c) (hc2 : c ≤ 2) :
    0 ≤ max (gapA ((1/2 : ℝ)^1) ((1/2)^5) ((3/2)^11) ((3/2)^0) c) (max (gapD ((1/2 : ℝ)^1) ((1/2)^5) ((3/2)^11) ((3/2)^0) c) (gapM ((1/2 : ℝ)^1) ((3/2)^11) ((3/2)^0) ((3/2)^1) c)) := by
  rcases le_or_gt c ((2 : ℝ) / 125) with h1 | h1
  ·
    apply le_trans _ (le_trans (le_max_right _ _) (le_max_right _ _))
    have h := affine_nonneg_of_endpoints (p := (175099 : ℝ) / 2048) (q := (0 : ℝ))
      (clo := (8192 : ℝ) / 949221) (chi := (2 : ℝ) / 125) (by norm_num) (by norm_num)
      hc1 h1 (by norm_num)
    have heq : gapM ((1/2 : ℝ)^1) ((3/2)^11) ((3/2)^0) ((3/2)^1) c = (175099 : ℝ) / 2048 * c + (0 : ℝ) := by
      rw [gapM_affine]; ring
    rw [heq]; exact h
  ·
    apply le_trans _ (le_trans (le_max_right _ _) (le_max_right _ _))
    have h := affine_nonneg_of_endpoints (p := (175099 : ℝ) / 2048) (q := (0 : ℝ))
      (clo := (2 : ℝ) / 125) (chi := (2 : ℝ)) (by norm_num) (by norm_num)
      (le_of_lt h1) hc2 (by norm_num)
    have heq : gapM ((1/2 : ℝ)^1) ((3/2)^11) ((3/2)^0) ((3/2)^1) c = (175099 : ℝ) / 2048 * c + (0 : ℝ) := by
      rw [gapM_affine]; ring
    rw [heq]; exact h

theorem max3_nonneg_delta5_s0_a2_t10 {c : ℝ} (hc1 : (8192 : ℝ) / 949221 ≤ c) (hc2 : c ≤ 2) :
    0 ≤ max (gapA ((1/2 : ℝ)^2) ((1/2)^5) ((3/2)^12) ((3/2)^0) c) (max (gapD ((1/2 : ℝ)^2) ((1/2)^5) ((3/2)^12) ((3/2)^0) c) (gapM ((1/2 : ℝ)^2) ((3/2)^12) ((3/2)^0) ((3/2)^2) c)) := by
  rcases le_or_gt c ((643072 : ℝ) / 66651279) with h1 | h1
  ·
    apply le_trans _ (le_trans (le_max_left _ _) (le_max_right _ _))
    have h := affine_nonneg_of_endpoints (p := (-16157231 : ℝ) / 262144) (q := (93 : ℝ) / 64)
      (clo := (8192 : ℝ) / 949221) (chi := (643072 : ℝ) / 66651279) (by norm_num) (by norm_num)
      hc1 h1 (by norm_num)
    have heq : gapD ((1/2 : ℝ)^2) ((1/2)^5) ((3/2)^12) ((3/2)^0) c = (-16157231 : ℝ) / 262144 * c + (93 : ℝ) / 64 := by
      rw [gapD_affine]; ring
    rw [heq]; exact h
  ·
    rcases le_or_gt c ((6 : ℝ) / 251) with h2 | h2
    ·
      apply le_trans _ (le_trans (le_max_right _ _) (le_max_right _ _))
      have h := affine_nonneg_of_endpoints (p := (1577939 : ℝ) / 8192) (q := (-1 : ℝ))
        (clo := (643072 : ℝ) / 66651279) (chi := (6 : ℝ) / 251) (by norm_num) (by norm_num)
        (le_of_lt h1) h2 (by norm_num)
      have heq : gapM ((1/2 : ℝ)^2) ((3/2)^12) ((3/2)^0) ((3/2)^2) c = (1577939 : ℝ) / 8192 * c + (-1 : ℝ) := by
        rw [gapM_affine]; ring
      rw [heq]; exact h
    ·
      apply le_trans _ (le_trans (le_max_right _ _) (le_max_right _ _))
      have h := affine_nonneg_of_endpoints (p := (1577939 : ℝ) / 8192) (q := (-1 : ℝ))
        (clo := (6 : ℝ) / 251) (chi := (2 : ℝ)) (by norm_num) (by norm_num)
        (le_of_lt h2) hc2 (by norm_num)
      have heq : gapM ((1/2 : ℝ)^2) ((3/2)^12) ((3/2)^0) ((3/2)^2) c = (1577939 : ℝ) / 8192 * c + (-1 : ℝ) := by
        rw [gapM_affine]; ring
      rw [heq]; exact h

theorem max3_nonneg_delta5_s1_a1_t10 {c : ℝ} (hc1 : (8192 : ℝ) / 949221 ≤ c) (hc2 : c ≤ 2) :
    0 ≤ max (gapA ((1/2 : ℝ)^1) ((1/2)^6) ((3/2)^11) ((3/2)^1) c) (max (gapD ((1/2 : ℝ)^1) ((1/2)^6) ((3/2)^11) ((3/2)^1) c) (gapM ((1/2 : ℝ)^1) ((3/2)^11) ((3/2)^1) ((3/2)^1) c)) := by
  rcases le_or_gt c ((649216 : ℝ) / 66648207) with h1 | h1
  ·
    apply le_trans _ (le_trans (le_max_left _ _) (le_max_right _ _))
    have h := affine_nonneg_of_endpoints (p := (-33029199 : ℝ) / 262144) (q := (189 : ℝ) / 128)
      (clo := (8192 : ℝ) / 949221) (chi := (649216 : ℝ) / 66648207) (by norm_num) (by norm_num)
      hc1 h1 (by norm_num)
    have heq : gapD ((1/2 : ℝ)^1) ((1/2)^6) ((3/2)^11) ((3/2)^1) c = (-33029199 : ℝ) / 262144 * c + (189 : ℝ) / 128 := by
      rw [gapD_affine]; ring
    rw [heq]; exact h
  ·
    rcases le_or_gt c ((1574882 : ℝ) / 133158189) with h2 | h2
    ·
      apply le_trans _ (le_trans (le_max_right _ _) (le_max_right _ _))
      have h := affine_nonneg_of_endpoints (p := (525297 : ℝ) / 4096) (q := (-1 : ℝ))
        (clo := (649216 : ℝ) / 66648207) (chi := (1574882 : ℝ) / 133158189) (by norm_num) (by norm_num)
        (le_of_lt h1) h2 (by norm_num)
      have heq : gapM ((1/2 : ℝ)^1) ((3/2)^11) ((3/2)^1) ((3/2)^1) c = (525297 : ℝ) / 4096 * c + (-1 : ℝ) := by
        rw [gapM_affine]; ring
      rw [heq]; exact h
    ·
      apply le_trans _ (le_trans (le_max_right _ _) (le_max_right _ _))
      have h := affine_nonneg_of_endpoints (p := (525297 : ℝ) / 4096) (q := (-1 : ℝ))
        (clo := (1574882 : ℝ) / 133158189) (chi := (2 : ℝ)) (by norm_num) (by norm_num)
        (le_of_lt h2) hc2 (by norm_num)
      have heq : gapM ((1/2 : ℝ)^1) ((3/2)^11) ((3/2)^1) ((3/2)^1) c = (525297 : ℝ) / 4096 * c + (-1 : ℝ) := by
        rw [gapM_affine]; ring
      rw [heq]; exact h

theorem max3_nonneg_delta5_s0_a1_t11 {c : ℝ} (hc1 : (8192 : ℝ) / 949221 ≤ c) (hc2 : c ≤ 2) :
    0 ≤ max (gapA ((1/2 : ℝ)^1) ((1/2)^5) ((3/2)^12) ((3/2)^0) c) (max (gapD ((1/2 : ℝ)^1) ((1/2)^5) ((3/2)^12) ((3/2)^0) c) (gapM ((1/2 : ℝ)^1) ((3/2)^12) ((3/2)^0) ((3/2)^1) c)) := by
  rcases le_or_gt c ((2 : ℝ) / 125) with h1 | h1
  ·
    apply le_trans _ (le_trans (le_max_right _ _) (le_max_right _ _))
    have h := affine_nonneg_of_endpoints (p := (527345 : ℝ) / 4096) (q := (0 : ℝ))
      (clo := (8192 : ℝ) / 949221) (chi := (2 : ℝ) / 125) (by norm_num) (by norm_num)
      hc1 h1 (by norm_num)
    have heq : gapM ((1/2 : ℝ)^1) ((3/2)^12) ((3/2)^0) ((3/2)^1) c = (527345 : ℝ) / 4096 * c + (0 : ℝ) := by
      rw [gapM_affine]; ring
    rw [heq]; exact h
  ·
    apply le_trans _ (le_trans (le_max_right _ _) (le_max_right _ _))
    have h := affine_nonneg_of_endpoints (p := (527345 : ℝ) / 4096) (q := (0 : ℝ))
      (clo := (2 : ℝ) / 125) (chi := (2 : ℝ)) (by norm_num) (by norm_num)
      (le_of_lt h1) hc2 (by norm_num)
    have heq : gapM ((1/2 : ℝ)^1) ((3/2)^12) ((3/2)^0) ((3/2)^1) c = (527345 : ℝ) / 4096 * c + (0 : ℝ) := by
      rw [gapM_affine]; ring
    rw [heq]; exact h

theorem max3_nonneg_delta5_s0_a2_t11 {c : ℝ} (hc1 : (8192 : ℝ) / 949221 ≤ c) (hc2 : c ≤ 2) :
    0 ≤ max (gapA ((1/2 : ℝ)^2) ((1/2)^5) ((3/2)^13) ((3/2)^0) c) (max (gapD ((1/2 : ℝ)^2) ((1/2)^5) ((3/2)^13) ((3/2)^0) c) (gapM ((1/2 : ℝ)^2) ((3/2)^13) ((3/2)^0) ((3/2)^2) c)) := by
  rcases le_or_gt c ((6 : ℝ) / 251) with h1 | h1
  ·
    apply le_trans _ (le_trans (le_max_right _ _) (le_max_right _ _))
    have h := affine_nonneg_of_endpoints (p := (4750201 : ℝ) / 16384) (q := (-1 : ℝ))
      (clo := (8192 : ℝ) / 949221) (chi := (6 : ℝ) / 251) (by norm_num) (by norm_num)
      hc1 h1 (by norm_num)
    have heq : gapM ((1/2 : ℝ)^2) ((3/2)^13) ((3/2)^0) ((3/2)^2) c = (4750201 : ℝ) / 16384 * c + (-1 : ℝ) := by
      rw [gapM_affine]; ring
    rw [heq]; exact h
  ·
    apply le_trans _ (le_trans (le_max_right _ _) (le_max_right _ _))
    have h := affine_nonneg_of_endpoints (p := (4750201 : ℝ) / 16384) (q := (-1 : ℝ))
      (clo := (6 : ℝ) / 251) (chi := (2 : ℝ)) (by norm_num) (by norm_num)
      (le_of_lt h1) hc2 (by norm_num)
    have heq : gapM ((1/2 : ℝ)^2) ((3/2)^13) ((3/2)^0) ((3/2)^2) c = (4750201 : ℝ) / 16384 * c + (-1 : ℝ) := by
      rw [gapM_affine]; ring
    rw [heq]; exact h

theorem max3_nonneg_delta5_s0_a3_t11 {c : ℝ} (hc1 : (8192 : ℝ) / 949221 ≤ c) (hc2 : c ≤ 2) :
    0 ≤ max (gapA ((1/2 : ℝ)^3) ((1/2)^5) ((3/2)^14) ((3/2)^0) c) (max (gapD ((1/2 : ℝ)^3) ((1/2)^5) ((3/2)^14) ((3/2)^0) c) (gapM ((1/2 : ℝ)^3) ((3/2)^14) ((3/2)^0) ((3/2)^3) c)) := by
  rcases le_or_gt c ((14 : ℝ) / 503) with h1 | h1
  ·
    apply le_trans _ (le_trans (le_max_right _ _) (le_max_right _ _))
    have h := affine_nonneg_of_endpoints (p := (33267791 : ℝ) / 65536) (q := (-3 : ℝ))
      (clo := (8192 : ℝ) / 949221) (chi := (14 : ℝ) / 503) (by norm_num) (by norm_num)
      hc1 h1 (by norm_num)
    have heq : gapM ((1/2 : ℝ)^3) ((3/2)^14) ((3/2)^0) ((3/2)^3) c = (33267791 : ℝ) / 65536 * c + (-3 : ℝ) := by
      rw [gapM_affine]; ring
    rw [heq]; exact h
  ·
    apply le_trans _ (le_trans (le_max_right _ _) (le_max_right _ _))
    have h := affine_nonneg_of_endpoints (p := (33267791 : ℝ) / 65536) (q := (-3 : ℝ))
      (clo := (14 : ℝ) / 503) (chi := (2 : ℝ)) (by norm_num) (by norm_num)
      (le_of_lt h1) hc2 (by norm_num)
    have heq : gapM ((1/2 : ℝ)^3) ((3/2)^14) ((3/2)^0) ((3/2)^3) c = (33267791 : ℝ) / 65536 * c + (-3 : ℝ) := by
      rw [gapM_affine]; ring
    rw [heq]; exact h

theorem max3_nonneg_delta5_s1_a1_t11 {c : ℝ} (hc1 : (8192 : ℝ) / 949221 ≤ c) (hc2 : c ≤ 2) :
    0 ≤ max (gapA ((1/2 : ℝ)^1) ((1/2)^6) ((3/2)^12) ((3/2)^1) c) (max (gapD ((1/2 : ℝ)^1) ((1/2)^6) ((3/2)^12) ((3/2)^1) c) (gapM ((1/2 : ℝ)^1) ((3/2)^12) ((3/2)^1) ((3/2)^1) c)) := by
  rcases le_or_gt c ((4212646 : ℝ) / 400770951) with h1 | h1
  ·
    apply le_trans _ (le_trans (le_max_right _ _) (le_max_right _ _))
    have h := affine_nonneg_of_endpoints (p := (1582035 : ℝ) / 8192) (q := (-1 : ℝ))
      (clo := (8192 : ℝ) / 949221) (chi := (4212646 : ℝ) / 400770951) (by norm_num) (by norm_num)
      hc1 h1 (by norm_num)
    have heq : gapM ((1/2 : ℝ)^1) ((3/2)^12) ((3/2)^1) ((3/2)^1) c = (1582035 : ℝ) / 8192 * c + (-1 : ℝ) := by
      rw [gapM_affine]; ring
    rw [heq]; exact h
  ·
    apply le_trans _ (le_trans (le_max_right _ _) (le_max_right _ _))
    have h := affine_nonneg_of_endpoints (p := (1582035 : ℝ) / 8192) (q := (-1 : ℝ))
      (clo := (4212646 : ℝ) / 400770951) (chi := (2 : ℝ)) (by norm_num) (by norm_num)
      (le_of_lt h1) hc2 (by norm_num)
    have heq : gapM ((1/2 : ℝ)^1) ((3/2)^12) ((3/2)^1) ((3/2)^1) c = (1582035 : ℝ) / 8192 * c + (-1 : ℝ) := by
      rw [gapM_affine]; ring
    rw [heq]; exact h

theorem max3_nonneg_delta5_s1_a2_t11 {c : ℝ} (hc1 : (8192 : ℝ) / 949221 ≤ c) (hc2 : c ≤ 2) :
    0 ≤ max (gapA ((1/2 : ℝ)^2) ((1/2)^6) ((3/2)^13) ((3/2)^1) c) (max (gapD ((1/2 : ℝ)^2) ((1/2)^6) ((3/2)^13) ((3/2)^1) c) (gapM ((1/2 : ℝ)^2) ((3/2)^13) ((3/2)^1) ((3/2)^2) c)) := by
  rcases le_or_gt c ((2185162 : ℝ) / 160971309) with h1 | h1
  ·
    apply le_trans _ (le_trans (le_max_right _ _) (le_max_right _ _))
    have h := affine_nonneg_of_endpoints (p := (14250603 : ℝ) / 32768) (q := (-3 : ℝ))
      (clo := (8192 : ℝ) / 949221) (chi := (2185162 : ℝ) / 160971309) (by norm_num) (by norm_num)
      hc1 h1 (by norm_num)
    have heq : gapM ((1/2 : ℝ)^2) ((3/2)^13) ((3/2)^1) ((3/2)^2) c = (14250603 : ℝ) / 32768 * c + (-3 : ℝ) := by
      rw [gapM_affine]; ring
    rw [heq]; exact h
  ·
    apply le_trans _ (le_trans (le_max_right _ _) (le_max_right _ _))
    have h := affine_nonneg_of_endpoints (p := (14250603 : ℝ) / 32768) (q := (-3 : ℝ))
      (clo := (2185162 : ℝ) / 160971309) (chi := (2 : ℝ)) (by norm_num) (by norm_num)
      (le_of_lt h1) hc2 (by norm_num)
    have heq : gapM ((1/2 : ℝ)^2) ((3/2)^13) ((3/2)^1) ((3/2)^2) c = (14250603 : ℝ) / 32768 * c + (-3 : ℝ) := by
      rw [gapM_affine]; ring
    rw [heq]; exact h

theorem max3_nonneg_delta5_s2_a1_t11 {c : ℝ} (hc1 : (8192 : ℝ) / 949221 ≤ c) (hc2 : c ≤ 2) :
    0 ≤ max (gapA ((1/2 : ℝ)^1) ((1/2)^7) ((3/2)^12) ((3/2)^2) c) (max (gapD ((1/2 : ℝ)^1) ((1/2)^7) ((3/2)^12) ((3/2)^2) c) (gapM ((1/2 : ℝ)^1) ((3/2)^12) ((3/2)^2) ((3/2)^1) c)) := by
  apply le_trans _ (le_trans (le_max_right _ _) (le_max_right _ _))
  have h := affine_nonneg_of_endpoints (p := (4746105 : ℝ) / 16384) (q := (-5 : ℝ) / 2)
    (clo := (8192 : ℝ) / 949221) (chi := (2 : ℝ)) (by norm_num) (by norm_num)
    hc1 hc2 (by norm_num)
  have heq : gapM ((1/2 : ℝ)^1) ((3/2)^12) ((3/2)^2) ((3/2)^1) c = (4746105 : ℝ) / 16384 * c + (-5 : ℝ) / 2 := by
    rw [gapM_affine]; ring
  rw [heq]; exact h

theorem max3_nonneg_delta5_s0_a1_t12 {c : ℝ} (hc1 : (8192 : ℝ) / 949221 ≤ c) (hc2 : c ≤ 2) :
    0 ≤ max (gapA ((1/2 : ℝ)^1) ((1/2)^5) ((3/2)^13) ((3/2)^0) c) (max (gapD ((1/2 : ℝ)^1) ((1/2)^5) ((3/2)^13) ((3/2)^0) c) (gapM ((1/2 : ℝ)^1) ((3/2)^13) ((3/2)^0) ((3/2)^1) c)) := by
  rcases le_or_gt c ((2 : ℝ) / 125) with h1 | h1
  ·
    apply le_trans _ (le_trans (le_max_right _ _) (le_max_right _ _))
    have h := affine_nonneg_of_endpoints (p := (1586131 : ℝ) / 8192) (q := (0 : ℝ))
      (clo := (8192 : ℝ) / 949221) (chi := (2 : ℝ) / 125) (by norm_num) (by norm_num)
      hc1 h1 (by norm_num)
    have heq : gapM ((1/2 : ℝ)^1) ((3/2)^13) ((3/2)^0) ((3/2)^1) c = (1586131 : ℝ) / 8192 * c + (0 : ℝ) := by
      rw [gapM_affine]; ring
    rw [heq]; exact h
  ·
    apply le_trans _ (le_trans (le_max_right _ _) (le_max_right _ _))
    have h := affine_nonneg_of_endpoints (p := (1586131 : ℝ) / 8192) (q := (0 : ℝ))
      (clo := (2 : ℝ) / 125) (chi := (2 : ℝ)) (by norm_num) (by norm_num)
      (le_of_lt h1) hc2 (by norm_num)
    have heq : gapM ((1/2 : ℝ)^1) ((3/2)^13) ((3/2)^0) ((3/2)^1) c = (1586131 : ℝ) / 8192 * c + (0 : ℝ) := by
      rw [gapM_affine]; ring
    rw [heq]; exact h

theorem max3_nonneg_delta5_s0_a2_t12 {c : ℝ} (hc1 : (8192 : ℝ) / 949221 ≤ c) (hc2 : c ≤ 2) :
    0 ≤ max (gapA ((1/2 : ℝ)^2) ((1/2)^5) ((3/2)^14) ((3/2)^0) c) (max (gapD ((1/2 : ℝ)^2) ((1/2)^5) ((3/2)^14) ((3/2)^0) c) (gapM ((1/2 : ℝ)^2) ((3/2)^14) ((3/2)^0) ((3/2)^2) c)) := by
  rcases le_or_gt c ((6 : ℝ) / 251) with h1 | h1
  ·
    apply le_trans _ (le_trans (le_max_right _ _) (le_max_right _ _))
    have h := affine_nonneg_of_endpoints (p := (14283371 : ℝ) / 32768) (q := (-1 : ℝ))
      (clo := (8192 : ℝ) / 949221) (chi := (6 : ℝ) / 251) (by norm_num) (by norm_num)
      hc1 h1 (by norm_num)
    have heq : gapM ((1/2 : ℝ)^2) ((3/2)^14) ((3/2)^0) ((3/2)^2) c = (14283371 : ℝ) / 32768 * c + (-1 : ℝ) := by
      rw [gapM_affine]; ring
    rw [heq]; exact h
  ·
    apply le_trans _ (le_trans (le_max_right _ _) (le_max_right _ _))
    have h := affine_nonneg_of_endpoints (p := (14283371 : ℝ) / 32768) (q := (-1 : ℝ))
      (clo := (6 : ℝ) / 251) (chi := (2 : ℝ)) (by norm_num) (by norm_num)
      (le_of_lt h1) hc2 (by norm_num)
    have heq : gapM ((1/2 : ℝ)^2) ((3/2)^14) ((3/2)^0) ((3/2)^2) c = (14283371 : ℝ) / 32768 * c + (-1 : ℝ) := by
      rw [gapM_affine]; ring
    rw [heq]; exact h

theorem max3_nonneg_delta5_s0_a3_t12 {c : ℝ} (hc1 : (8192 : ℝ) / 949221 ≤ c) (hc2 : c ≤ 2) :
    0 ≤ max (gapA ((1/2 : ℝ)^3) ((1/2)^5) ((3/2)^15) ((3/2)^0) c) (max (gapD ((1/2 : ℝ)^3) ((1/2)^5) ((3/2)^15) ((3/2)^0) c) (gapM ((1/2 : ℝ)^3) ((3/2)^15) ((3/2)^0) ((3/2)^3) c)) := by
  rcases le_or_gt c ((14 : ℝ) / 503) with h1 | h1
  ·
    apply le_trans _ (le_trans (le_max_right _ _) (le_max_right _ _))
    have h := affine_nonneg_of_endpoints (p := (100016365 : ℝ) / 131072) (q := (-3 : ℝ))
      (clo := (8192 : ℝ) / 949221) (chi := (14 : ℝ) / 503) (by norm_num) (by norm_num)
      hc1 h1 (by norm_num)
    have heq : gapM ((1/2 : ℝ)^3) ((3/2)^15) ((3/2)^0) ((3/2)^3) c = (100016365 : ℝ) / 131072 * c + (-3 : ℝ) := by
      rw [gapM_affine]; ring
    rw [heq]; exact h
  ·
    apply le_trans _ (le_trans (le_max_right _ _) (le_max_right _ _))
    have h := affine_nonneg_of_endpoints (p := (100016365 : ℝ) / 131072) (q := (-3 : ℝ))
      (clo := (14 : ℝ) / 503) (chi := (2 : ℝ)) (by norm_num) (by norm_num)
      (le_of_lt h1) hc2 (by norm_num)
    have heq : gapM ((1/2 : ℝ)^3) ((3/2)^15) ((3/2)^0) ((3/2)^3) c = (100016365 : ℝ) / 131072 * c + (-3 : ℝ) := by
      rw [gapM_affine]; ring
    rw [heq]; exact h

theorem max3_nonneg_delta5_s0_a4_t12 {c : ℝ} (hc1 : (8192 : ℝ) / 949221 ≤ c) (hc2 : c ≤ 2) :
    0 ≤ max (gapA ((1/2 : ℝ)^4) ((1/2)^5) ((3/2)^16) ((3/2)^0) c) (max (gapD ((1/2 : ℝ)^4) ((1/2)^5) ((3/2)^16) ((3/2)^0) c) (gapM ((1/2 : ℝ)^4) ((3/2)^16) ((3/2)^0) ((3/2)^4) c)) := by
  rcases le_or_gt c ((30 : ℝ) / 1007) with h1 | h1
  ·
    apply le_trans _ (le_trans (le_max_right _ _) (le_max_right _ _))
    have h := affine_nonneg_of_endpoints (p := (643079375 : ℝ) / 524288) (q := (-25 : ℝ) / 4)
      (clo := (8192 : ℝ) / 949221) (chi := (30 : ℝ) / 1007) (by norm_num) (by norm_num)
      hc1 h1 (by norm_num)
    have heq : gapM ((1/2 : ℝ)^4) ((3/2)^16) ((3/2)^0) ((3/2)^4) c = (643079375 : ℝ) / 524288 * c + (-25 : ℝ) / 4 := by
      rw [gapM_affine]; ring
    rw [heq]; exact h
  ·
    apply le_trans _ (le_trans (le_max_right _ _) (le_max_right _ _))
    have h := affine_nonneg_of_endpoints (p := (643079375 : ℝ) / 524288) (q := (-25 : ℝ) / 4)
      (clo := (30 : ℝ) / 1007) (chi := (2 : ℝ)) (by norm_num) (by norm_num)
      (le_of_lt h1) hc2 (by norm_num)
    have heq : gapM ((1/2 : ℝ)^4) ((3/2)^16) ((3/2)^0) ((3/2)^4) c = (643079375 : ℝ) / 524288 * c + (-25 : ℝ) / 4 := by
      rw [gapM_affine]; ring
    rw [heq]; exact h

theorem max3_nonneg_delta5_s1_a1_t12 {c : ℝ} (hc1 : (8192 : ℝ) / 949221 ≤ c) (hc2 : c ≤ 2) :
    0 ≤ max (gapA ((1/2 : ℝ)^1) ((1/2)^6) ((3/2)^13) ((3/2)^1) c) (max (gapD ((1/2 : ℝ)^1) ((1/2)^6) ((3/2)^13) ((3/2)^1) c) (gapM ((1/2 : ℝ)^1) ((3/2)^13) ((3/2)^1) ((3/2)^1) c)) := by
  rcases le_or_gt c ((11613938 : ℝ) / 1204905621) with h1 | h1
  ·
    apply le_trans _ (le_trans (le_max_right _ _) (le_max_right _ _))
    have h := affine_nonneg_of_endpoints (p := (4758393 : ℝ) / 16384) (q := (-1 : ℝ))
      (clo := (8192 : ℝ) / 949221) (chi := (11613938 : ℝ) / 1204905621) (by norm_num) (by norm_num)
      hc1 h1 (by norm_num)
    have heq : gapM ((1/2 : ℝ)^1) ((3/2)^13) ((3/2)^1) ((3/2)^1) c = (4758393 : ℝ) / 16384 * c + (-1 : ℝ) := by
      rw [gapM_affine]; ring
    rw [heq]; exact h
  ·
    apply le_trans _ (le_trans (le_max_right _ _) (le_max_right _ _))
    have h := affine_nonneg_of_endpoints (p := (4758393 : ℝ) / 16384) (q := (-1 : ℝ))
      (clo := (11613938 : ℝ) / 1204905621) (chi := (2 : ℝ)) (by norm_num) (by norm_num)
      (le_of_lt h1) hc2 (by norm_num)
    have heq : gapM ((1/2 : ℝ)^1) ((3/2)^13) ((3/2)^1) ((3/2)^1) c = (4758393 : ℝ) / 16384 * c + (-1 : ℝ) := by
      rw [gapM_affine]; ring
    rw [heq]; exact h

theorem max3_nonneg_delta5_s1_a2_t12 {c : ℝ} (hc1 : (8192 : ℝ) / 949221 ≤ c) (hc2 : c ≤ 2) :
    0 ≤ max (gapA ((1/2 : ℝ)^2) ((1/2)^6) ((3/2)^14) ((3/2)^1) c) (max (gapD ((1/2 : ℝ)^2) ((1/2)^6) ((3/2)^14) ((3/2)^1) c) (gapM ((1/2 : ℝ)^2) ((3/2)^14) ((3/2)^1) ((3/2)^2) c)) := by
  rcases le_or_gt c ((31417558 : ℝ) / 2418034851) with h1 | h1
  ·
    apply le_trans _ (le_trans (le_max_right _ _) (le_max_right _ _))
    have h := affine_nonneg_of_endpoints (p := (42850113 : ℝ) / 65536) (q := (-3 : ℝ))
      (clo := (8192 : ℝ) / 949221) (chi := (31417558 : ℝ) / 2418034851) (by norm_num) (by norm_num)
      hc1 h1 (by norm_num)
    have heq : gapM ((1/2 : ℝ)^2) ((3/2)^14) ((3/2)^1) ((3/2)^2) c = (42850113 : ℝ) / 65536 * c + (-3 : ℝ) := by
      rw [gapM_affine]; ring
    rw [heq]; exact h
  ·
    apply le_trans _ (le_trans (le_max_right _ _) (le_max_right _ _))
    have h := affine_nonneg_of_endpoints (p := (42850113 : ℝ) / 65536) (q := (-3 : ℝ))
      (clo := (31417558 : ℝ) / 2418034851) (chi := (2 : ℝ)) (by norm_num) (by norm_num)
      (le_of_lt h1) hc2 (by norm_num)
    have heq : gapM ((1/2 : ℝ)^2) ((3/2)^14) ((3/2)^1) ((3/2)^2) c = (42850113 : ℝ) / 65536 * c + (-3 : ℝ) := by
      rw [gapM_affine]; ring
    rw [heq]; exact h

theorem max3_nonneg_delta5_s1_a3_t12 {c : ℝ} (hc1 : (8192 : ℝ) / 949221 ≤ c) (hc2 : c ≤ 2) :
    0 ≤ max (gapA ((1/2 : ℝ)^3) ((1/2)^6) ((3/2)^15) ((3/2)^1) c) (max (gapD ((1/2 : ℝ)^3) ((1/2)^6) ((3/2)^15) ((3/2)^1) c) (gapM ((1/2 : ℝ)^3) ((3/2)^15) ((3/2)^1) ((3/2)^3) c)) := by
  rcases le_or_gt c ((90746498 : ℝ) / 6229879761) with h1 | h1
  ·
    apply le_trans _ (le_trans (le_max_right _ _) (le_max_right _ _))
    have h := affine_nonneg_of_endpoints (p := (300049095 : ℝ) / 262144) (q := (-25 : ℝ) / 4)
      (clo := (8192 : ℝ) / 949221) (chi := (90746498 : ℝ) / 6229879761) (by norm_num) (by norm_num)
      hc1 h1 (by norm_num)
    have heq : gapM ((1/2 : ℝ)^3) ((3/2)^15) ((3/2)^1) ((3/2)^3) c = (300049095 : ℝ) / 262144 * c + (-25 : ℝ) / 4 := by
      rw [gapM_affine]; ring
    rw [heq]; exact h
  ·
    apply le_trans _ (le_trans (le_max_right _ _) (le_max_right _ _))
    have h := affine_nonneg_of_endpoints (p := (300049095 : ℝ) / 262144) (q := (-25 : ℝ) / 4)
      (clo := (90746498 : ℝ) / 6229879761) (chi := (2 : ℝ)) (by norm_num) (by norm_num)
      (le_of_lt h1) hc2 (by norm_num)
    have heq : gapM ((1/2 : ℝ)^3) ((3/2)^15) ((3/2)^1) ((3/2)^3) c = (300049095 : ℝ) / 262144 * c + (-25 : ℝ) / 4 := by
      rw [gapM_affine]; ring
    rw [heq]; exact h

end CollatzConjecture.CdeaGap
