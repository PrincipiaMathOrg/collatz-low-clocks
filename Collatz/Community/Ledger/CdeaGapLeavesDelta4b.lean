import Mathlib
import Collatz.Community.Ledger.CdeaGapLeavesDelta4a

/-! [lean-c] Stage16 for lean-febf58d527c2: finite leaves
delta=4 t=11..11: max(DA,DD,DM)>=0 on [thr,2] for
15 product>1 box tuples (exact breakpoint partition,
affine endpoint lemma). 3-gap subsystem only; full delta=4..9
components / winning-set equality NOT established. -/
namespace CollatzConjecture.CdeaGap

theorem max3_nonneg_delta4_s0_a1_t11 {c : ℝ} (hc1 : (1193954 : ℝ) / 66903183 ≤ c) (hc2 : c ≤ 2) :
    0 ≤ max (gapA ((1/2 : ℝ)^1) ((1/2)^4) ((3/2)^12) ((3/2)^0) c) (max (gapD ((1/2 : ℝ)^1) ((1/2)^4) ((3/2)^12) ((3/2)^0) c) (gapM ((1/2 : ℝ)^1) ((3/2)^12) ((3/2)^0) ((3/2)^1) c)) := by
  rcases le_or_gt c ((2 : ℝ) / 61) with h1 | h1
  ·
    apply le_trans _ (le_trans (le_max_right _ _) (le_max_right _ _))
    have h := affine_nonneg_of_endpoints (p := (527345 : ℝ) / 4096) (q := (0 : ℝ))
      (clo := (1193954 : ℝ) / 66903183) (chi := (2 : ℝ) / 61) (by norm_num) (by norm_num)
      hc1 h1 (by norm_num)
    have heq : gapM ((1/2 : ℝ)^1) ((3/2)^12) ((3/2)^0) ((3/2)^1) c = (527345 : ℝ) / 4096 * c + (0 : ℝ) := by
      rw [gapM_affine]; ring
    rw [heq]; exact h
  ·
    apply le_trans _ (le_trans (le_max_right _ _) (le_max_right _ _))
    have h := affine_nonneg_of_endpoints (p := (527345 : ℝ) / 4096) (q := (0 : ℝ))
      (clo := (2 : ℝ) / 61) (chi := (2 : ℝ)) (by norm_num) (by norm_num)
      (le_of_lt h1) hc2 (by norm_num)
    have heq : gapM ((1/2 : ℝ)^1) ((3/2)^12) ((3/2)^0) ((3/2)^1) c = (527345 : ℝ) / 4096 * c + (0 : ℝ) := by
      rw [gapM_affine]; ring
    rw [heq]; exact h

theorem max3_nonneg_delta4_s0_a2_t11 {c : ℝ} (hc1 : (1193954 : ℝ) / 66903183 ≤ c) (hc2 : c ≤ 2) :
    0 ≤ max (gapA ((1/2 : ℝ)^2) ((1/2)^4) ((3/2)^13) ((3/2)^0) c) (max (gapD ((1/2 : ℝ)^2) ((1/2)^4) ((3/2)^13) ((3/2)^0) c) (gapM ((1/2 : ℝ)^2) ((3/2)^13) ((3/2)^0) ((3/2)^2) c)) := by
  rcases le_or_gt c ((2 : ℝ) / 41) with h1 | h1
  ·
    apply le_trans _ (le_trans (le_max_right _ _) (le_max_right _ _))
    have h := affine_nonneg_of_endpoints (p := (4750201 : ℝ) / 16384) (q := (-1 : ℝ))
      (clo := (1193954 : ℝ) / 66903183) (chi := (2 : ℝ) / 41) (by norm_num) (by norm_num)
      hc1 h1 (by norm_num)
    have heq : gapM ((1/2 : ℝ)^2) ((3/2)^13) ((3/2)^0) ((3/2)^2) c = (4750201 : ℝ) / 16384 * c + (-1 : ℝ) := by
      rw [gapM_affine]; ring
    rw [heq]; exact h
  ·
    apply le_trans _ (le_trans (le_max_right _ _) (le_max_right _ _))
    have h := affine_nonneg_of_endpoints (p := (4750201 : ℝ) / 16384) (q := (-1 : ℝ))
      (clo := (2 : ℝ) / 41) (chi := (2 : ℝ)) (by norm_num) (by norm_num)
      (le_of_lt h1) hc2 (by norm_num)
    have heq : gapM ((1/2 : ℝ)^2) ((3/2)^13) ((3/2)^0) ((3/2)^2) c = (4750201 : ℝ) / 16384 * c + (-1 : ℝ) := by
      rw [gapM_affine]; ring
    rw [heq]; exact h

theorem max3_nonneg_delta4_s0_a3_t11 {c : ℝ} (hc1 : (1193954 : ℝ) / 66903183 ≤ c) (hc2 : c ≤ 2) :
    0 ≤ max (gapA ((1/2 : ℝ)^3) ((1/2)^4) ((3/2)^14) ((3/2)^0) c) (max (gapD ((1/2 : ℝ)^3) ((1/2)^4) ((3/2)^14) ((3/2)^0) c) (gapM ((1/2 : ℝ)^3) ((3/2)^14) ((3/2)^0) ((3/2)^3) c)) := by
  rcases le_or_gt c ((14 : ℝ) / 247) with h1 | h1
  ·
    apply le_trans _ (le_trans (le_max_right _ _) (le_max_right _ _))
    have h := affine_nonneg_of_endpoints (p := (33267791 : ℝ) / 65536) (q := (-3 : ℝ))
      (clo := (1193954 : ℝ) / 66903183) (chi := (14 : ℝ) / 247) (by norm_num) (by norm_num)
      hc1 h1 (by norm_num)
    have heq : gapM ((1/2 : ℝ)^3) ((3/2)^14) ((3/2)^0) ((3/2)^3) c = (33267791 : ℝ) / 65536 * c + (-3 : ℝ) := by
      rw [gapM_affine]; ring
    rw [heq]; exact h
  ·
    apply le_trans _ (le_trans (le_max_right _ _) (le_max_right _ _))
    have h := affine_nonneg_of_endpoints (p := (33267791 : ℝ) / 65536) (q := (-3 : ℝ))
      (clo := (14 : ℝ) / 247) (chi := (2 : ℝ)) (by norm_num) (by norm_num)
      (le_of_lt h1) hc2 (by norm_num)
    have heq : gapM ((1/2 : ℝ)^3) ((3/2)^14) ((3/2)^0) ((3/2)^3) c = (33267791 : ℝ) / 65536 * c + (-3 : ℝ) := by
      rw [gapM_affine]; ring
    rw [heq]; exact h

theorem max3_nonneg_delta4_s0_a4_t11 {c : ℝ} (hc1 : (1193954 : ℝ) / 66903183 ≤ c) (hc2 : c ≤ 2) :
    0 ≤ max (gapA ((1/2 : ℝ)^4) ((1/2)^4) ((3/2)^15) ((3/2)^0) c) (max (gapD ((1/2 : ℝ)^4) ((1/2)^4) ((3/2)^15) ((3/2)^0) c) (gapM ((1/2 : ℝ)^4) ((3/2)^15) ((3/2)^0) ((3/2)^4) c)) := by
  rcases le_or_gt c ((2 : ℝ) / 33) with h1 | h1
  ·
    apply le_trans _ (le_trans (le_max_right _ _) (le_max_right _ _))
    have h := affine_nonneg_of_endpoints (p := (213922885 : ℝ) / 262144) (q := (-25 : ℝ) / 4)
      (clo := (1193954 : ℝ) / 66903183) (chi := (2 : ℝ) / 33) (by norm_num) (by norm_num)
      hc1 h1 (by norm_num)
    have heq : gapM ((1/2 : ℝ)^4) ((3/2)^15) ((3/2)^0) ((3/2)^4) c = (213922885 : ℝ) / 262144 * c + (-25 : ℝ) / 4 := by
      rw [gapM_affine]; ring
    rw [heq]; exact h
  ·
    apply le_trans _ (le_trans (le_max_right _ _) (le_max_right _ _))
    have h := affine_nonneg_of_endpoints (p := (213922885 : ℝ) / 262144) (q := (-25 : ℝ) / 4)
      (clo := (2 : ℝ) / 33) (chi := (2 : ℝ)) (by norm_num) (by norm_num)
      (le_of_lt h1) hc2 (by norm_num)
    have heq : gapM ((1/2 : ℝ)^4) ((3/2)^15) ((3/2)^0) ((3/2)^4) c = (213922885 : ℝ) / 262144 * c + (-25 : ℝ) / 4 := by
      rw [gapM_affine]; ring
    rw [heq]; exact h

theorem max3_nonneg_delta4_s0_a5_t11 {c : ℝ} (hc1 : (1193954 : ℝ) / 66903183 ≤ c) (hc2 : c ≤ 2) :
    0 ≤ max (gapA ((1/2 : ℝ)^5) ((1/2)^4) ((3/2)^16) ((3/2)^0) c) (max (gapD ((1/2 : ℝ)^5) ((1/2)^4) ((3/2)^16) ((3/2)^0) c) (gapM ((1/2 : ℝ)^5) ((3/2)^16) ((3/2)^0) ((3/2)^5) c)) := by
  rcases le_or_gt c ((62 : ℝ) / 991) with h1 | h1
  ·
    apply le_trans _ (le_trans (le_max_right _ _) (le_max_right _ _))
    have h := affine_nonneg_of_endpoints (p := (1326518495 : ℝ) / 1048576) (q := (-45 : ℝ) / 4)
      (clo := (1193954 : ℝ) / 66903183) (chi := (62 : ℝ) / 991) (by norm_num) (by norm_num)
      hc1 h1 (by norm_num)
    have heq : gapM ((1/2 : ℝ)^5) ((3/2)^16) ((3/2)^0) ((3/2)^5) c = (1326518495 : ℝ) / 1048576 * c + (-45 : ℝ) / 4 := by
      rw [gapM_affine]; ring
    rw [heq]; exact h
  ·
    apply le_trans _ (le_trans (le_max_right _ _) (le_max_right _ _))
    have h := affine_nonneg_of_endpoints (p := (1326518495 : ℝ) / 1048576) (q := (-45 : ℝ) / 4)
      (clo := (62 : ℝ) / 991) (chi := (2 : ℝ)) (by norm_num) (by norm_num)
      (le_of_lt h1) hc2 (by norm_num)
    have heq : gapM ((1/2 : ℝ)^5) ((3/2)^16) ((3/2)^0) ((3/2)^5) c = (1326518495 : ℝ) / 1048576 * c + (-45 : ℝ) / 4 := by
      rw [gapM_affine]; ring
    rw [heq]; exact h

theorem max3_nonneg_delta4_s1_a1_t11 {c : ℝ} (hc1 : (1193954 : ℝ) / 66903183 ≤ c) (hc2 : c ≤ 2) :
    0 ≤ max (gapA ((1/2 : ℝ)^1) ((1/2)^5) ((3/2)^12) ((3/2)^1) c) (max (gapD ((1/2 : ℝ)^1) ((1/2)^5) ((3/2)^12) ((3/2)^1) c) (gapM ((1/2 : ℝ)^1) ((3/2)^12) ((3/2)^1) ((3/2)^1) c)) := by
  rcases le_or_gt c ((3688358 : ℝ) / 198008327) with h1 | h1
  ·
    apply le_trans _ (le_trans (le_max_right _ _) (le_max_right _ _))
    have h := affine_nonneg_of_endpoints (p := (1582035 : ℝ) / 8192) (q := (-1 : ℝ))
      (clo := (1193954 : ℝ) / 66903183) (chi := (3688358 : ℝ) / 198008327) (by norm_num) (by norm_num)
      hc1 h1 (by norm_num)
    have heq : gapM ((1/2 : ℝ)^1) ((3/2)^12) ((3/2)^1) ((3/2)^1) c = (1582035 : ℝ) / 8192 * c + (-1 : ℝ) := by
      rw [gapM_affine]; ring
    rw [heq]; exact h
  ·
    apply le_trans _ (le_trans (le_max_right _ _) (le_max_right _ _))
    have h := affine_nonneg_of_endpoints (p := (1582035 : ℝ) / 8192) (q := (-1 : ℝ))
      (clo := (3688358 : ℝ) / 198008327) (chi := (2 : ℝ)) (by norm_num) (by norm_num)
      (le_of_lt h1) hc2 (by norm_num)
    have heq : gapM ((1/2 : ℝ)^1) ((3/2)^12) ((3/2)^1) ((3/2)^1) c = (1582035 : ℝ) / 8192 * c + (-1 : ℝ) := by
      rw [gapM_affine]; ring
    rw [heq]; exact h

theorem max3_nonneg_delta4_s1_a2_t11 {c : ℝ} (hc1 : (1193954 : ℝ) / 66903183 ≤ c) (hc2 : c ≤ 2) :
    0 ≤ max (gapA ((1/2 : ℝ)^2) ((1/2)^5) ((3/2)^13) ((3/2)^1) c) (max (gapD ((1/2 : ℝ)^2) ((1/2)^5) ((3/2)^13) ((3/2)^1) c) (gapM ((1/2 : ℝ)^2) ((3/2)^13) ((3/2)^1) ((3/2)^2) c)) := by
  rcases le_or_gt c ((30680278 : ℝ) / 1195372451) with h1 | h1
  ·
    apply le_trans _ (le_trans (le_max_right _ _) (le_max_right _ _))
    have h := affine_nonneg_of_endpoints (p := (14250603 : ℝ) / 32768) (q := (-3 : ℝ))
      (clo := (1193954 : ℝ) / 66903183) (chi := (30680278 : ℝ) / 1195372451) (by norm_num) (by norm_num)
      hc1 h1 (by norm_num)
    have heq : gapM ((1/2 : ℝ)^2) ((3/2)^13) ((3/2)^1) ((3/2)^2) c = (14250603 : ℝ) / 32768 * c + (-3 : ℝ) := by
      rw [gapM_affine]; ring
    rw [heq]; exact h
  ·
    apply le_trans _ (le_trans (le_max_right _ _) (le_max_right _ _))
    have h := affine_nonneg_of_endpoints (p := (14250603 : ℝ) / 32768) (q := (-3 : ℝ))
      (clo := (30680278 : ℝ) / 1195372451) (chi := (2 : ℝ)) (by norm_num) (by norm_num)
      (le_of_lt h1) hc2 (by norm_num)
    have heq : gapM ((1/2 : ℝ)^2) ((3/2)^13) ((3/2)^1) ((3/2)^2) c = (14250603 : ℝ) / 32768 * c + (-3 : ℝ) := by
      rw [gapM_affine]; ring
    rw [heq]; exact h

theorem max3_nonneg_delta4_s1_a3_t11 {c : ℝ} (hc1 : (1193954 : ℝ) / 66903183 ≤ c) (hc2 : c ≤ 2) :
    0 ≤ max (gapA ((1/2 : ℝ)^3) ((1/2)^5) ((3/2)^14) ((3/2)^1) c) (max (gapD ((1/2 : ℝ)^3) ((1/2)^5) ((3/2)^14) ((3/2)^1) c) (gapM ((1/2 : ℝ)^3) ((3/2)^14) ((3/2)^1) ((3/2)^3) c)) := by
  rcases le_or_gt c ((208781786 : ℝ) / 7196839997) with h1 | h1
  ·
    apply le_trans _ (le_trans (le_max_right _ _) (le_max_right _ _))
    have h := affine_nonneg_of_endpoints (p := (99803373 : ℝ) / 131072) (q := (-25 : ℝ) / 4)
      (clo := (1193954 : ℝ) / 66903183) (chi := (208781786 : ℝ) / 7196839997) (by norm_num) (by norm_num)
      hc1 h1 (by norm_num)
    have heq : gapM ((1/2 : ℝ)^3) ((3/2)^14) ((3/2)^1) ((3/2)^3) c = (99803373 : ℝ) / 131072 * c + (-25 : ℝ) / 4 := by
      rw [gapM_affine]; ring
    rw [heq]; exact h
  ·
    apply le_trans _ (le_trans (le_max_right _ _) (le_max_right _ _))
    have h := affine_nonneg_of_endpoints (p := (99803373 : ℝ) / 131072) (q := (-25 : ℝ) / 4)
      (clo := (208781786 : ℝ) / 7196839997) (chi := (2 : ℝ)) (by norm_num) (by norm_num)
      (le_of_lt h1) hc2 (by norm_num)
    have heq : gapM ((1/2 : ℝ)^3) ((3/2)^14) ((3/2)^1) ((3/2)^3) c = (99803373 : ℝ) / 131072 * c + (-25 : ℝ) / 4 := by
      rw [gapM_affine]; ring
    rw [heq]; exact h

theorem max3_nonneg_delta4_s1_a4_t11 {c : ℝ} (hc1 : (1193954 : ℝ) / 66903183 ≤ c) (hc2 : c ≤ 2) :
    0 ≤ max (gapA ((1/2 : ℝ)^4) ((1/2)^5) ((3/2)^15) ((3/2)^1) c) (max (gapD ((1/2 : ℝ)^4) ((1/2)^5) ((3/2)^15) ((3/2)^1) c) (gapM ((1/2 : ℝ)^4) ((3/2)^15) ((3/2)^1) ((3/2)^4) c)) := by
  rcases le_or_gt c ((1322924446 : ℝ) / 43265308847) with h1 | h1
  ·
    apply le_trans _ (le_trans (le_max_right _ _) (le_max_right _ _))
    have h := affine_nonneg_of_endpoints (p := (641768655 : ℝ) / 524288) (q := (-45 : ℝ) / 4)
      (clo := (1193954 : ℝ) / 66903183) (chi := (1322924446 : ℝ) / 43265308847) (by norm_num) (by norm_num)
      hc1 h1 (by norm_num)
    have heq : gapM ((1/2 : ℝ)^4) ((3/2)^15) ((3/2)^1) ((3/2)^4) c = (641768655 : ℝ) / 524288 * c + (-45 : ℝ) / 4 := by
      rw [gapM_affine]; ring
    rw [heq]; exact h
  ·
    apply le_trans _ (le_trans (le_max_right _ _) (le_max_right _ _))
    have h := affine_nonneg_of_endpoints (p := (641768655 : ℝ) / 524288) (q := (-45 : ℝ) / 4)
      (clo := (1322924446 : ℝ) / 43265308847) (chi := (2 : ℝ)) (by norm_num) (by norm_num)
      (le_of_lt h1) hc2 (by norm_num)
    have heq : gapM ((1/2 : ℝ)^4) ((3/2)^15) ((3/2)^1) ((3/2)^4) c = (641768655 : ℝ) / 524288 * c + (-45 : ℝ) / 4 := by
      rw [gapM_affine]; ring
    rw [heq]; exact h

theorem max3_nonneg_delta4_s2_a1_t11 {c : ℝ} (hc1 : (1193954 : ℝ) / 66903183 ≤ c) (hc2 : c ≤ 2) :
    0 ≤ max (gapA ((1/2 : ℝ)^1) ((1/2)^6) ((3/2)^12) ((3/2)^2) c) (max (gapD ((1/2 : ℝ)^1) ((1/2)^6) ((3/2)^12) ((3/2)^2) c) (gapM ((1/2 : ℝ)^1) ((3/2)^12) ((3/2)^2) ((3/2)^1) c)) := by
  apply le_trans _ (le_trans (le_max_right _ _) (le_max_right _ _))
  have h := affine_nonneg_of_endpoints (p := (4746105 : ℝ) / 16384) (q := (-5 : ℝ) / 2)
    (clo := (1193954 : ℝ) / 66903183) (chi := (2 : ℝ)) (by norm_num) (by norm_num)
    hc1 hc2 (by norm_num)
  have heq : gapM ((1/2 : ℝ)^1) ((3/2)^12) ((3/2)^2) ((3/2)^1) c = (4746105 : ℝ) / 16384 * c + (-5 : ℝ) / 2 := by
    rw [gapM_affine]; ring
  rw [heq]; exact h

theorem max3_nonneg_delta4_s2_a2_t11 {c : ℝ} (hc1 : (1193954 : ℝ) / 66903183 ≤ c) (hc2 : c ≤ 2) :
    0 ≤ max (gapA ((1/2 : ℝ)^2) ((1/2)^6) ((3/2)^13) ((3/2)^2) c) (max (gapD ((1/2 : ℝ)^2) ((1/2)^6) ((3/2)^13) ((3/2)^2) c) (gapM ((1/2 : ℝ)^2) ((3/2)^13) ((3/2)^2) ((3/2)^2) c)) := by
  apply le_trans _ (le_trans (le_max_right _ _) (le_max_right _ _))
  have h := affine_nonneg_of_endpoints (p := (42751809 : ℝ) / 65536) (q := (-6 : ℝ))
    (clo := (1193954 : ℝ) / 66903183) (chi := (2 : ℝ)) (by norm_num) (by norm_num)
    hc1 hc2 (by norm_num)
  have heq : gapM ((1/2 : ℝ)^2) ((3/2)^13) ((3/2)^2) ((3/2)^2) c = (42751809 : ℝ) / 65536 * c + (-6 : ℝ) := by
    rw [gapM_affine]; ring
  rw [heq]; exact h

theorem max3_nonneg_delta4_s2_a3_t11 {c : ℝ} (hc1 : (1193954 : ℝ) / 66903183 ≤ c) (hc2 : c ≤ 2) :
    0 ≤ max (gapA ((1/2 : ℝ)^3) ((1/2)^6) ((3/2)^14) ((3/2)^2) c) (max (gapD ((1/2 : ℝ)^3) ((1/2)^6) ((3/2)^14) ((3/2)^2) c) (gapM ((1/2 : ℝ)^3) ((3/2)^14) ((3/2)^2) ((3/2)^3) c)) := by
  apply le_trans _ (le_trans (le_max_right _ _) (le_max_right _ _))
  have h := affine_nonneg_of_endpoints (p := (299410119 : ℝ) / 262144) (q := (-89 : ℝ) / 8)
    (clo := (1193954 : ℝ) / 66903183) (chi := (2 : ℝ)) (by norm_num) (by norm_num)
    hc1 hc2 (by norm_num)
  have heq : gapM ((1/2 : ℝ)^3) ((3/2)^14) ((3/2)^2) ((3/2)^3) c = (299410119 : ℝ) / 262144 * c + (-89 : ℝ) / 8 := by
    rw [gapM_affine]; ring
  rw [heq]; exact h

theorem max3_nonneg_delta4_s3_a1_t11 {c : ℝ} (hc1 : (1193954 : ℝ) / 66903183 ≤ c) (hc2 : c ≤ 2) :
    0 ≤ max (gapA ((1/2 : ℝ)^1) ((1/2)^7) ((3/2)^12) ((3/2)^3) c) (max (gapD ((1/2 : ℝ)^1) ((1/2)^7) ((3/2)^12) ((3/2)^3) c) (gapM ((1/2 : ℝ)^1) ((3/2)^12) ((3/2)^3) ((3/2)^1) c)) := by
  apply le_trans _ (le_trans (le_max_right _ _) (le_max_right _ _))
  have h := affine_nonneg_of_endpoints (p := (14238315 : ℝ) / 32768) (q := (-19 : ℝ) / 4)
    (clo := (1193954 : ℝ) / 66903183) (chi := (2 : ℝ)) (by norm_num) (by norm_num)
    hc1 hc2 (by norm_num)
  have heq : gapM ((1/2 : ℝ)^1) ((3/2)^12) ((3/2)^3) ((3/2)^1) c = (14238315 : ℝ) / 32768 * c + (-19 : ℝ) / 4 := by
    rw [gapM_affine]; ring
  rw [heq]; exact h

theorem max3_nonneg_delta4_s3_a2_t11 {c : ℝ} (hc1 : (1193954 : ℝ) / 66903183 ≤ c) (hc2 : c ≤ 2) :
    0 ≤ max (gapA ((1/2 : ℝ)^2) ((1/2)^7) ((3/2)^13) ((3/2)^3) c) (max (gapD ((1/2 : ℝ)^2) ((1/2)^7) ((3/2)^13) ((3/2)^3) c) (gapM ((1/2 : ℝ)^2) ((3/2)^13) ((3/2)^3) ((3/2)^2) c)) := by
  apply le_trans _ (le_max_left _ _)
  have h := affine_nonneg_of_endpoints (p := (32845806909 : ℝ) / 33554432) (q := (-163743171 : ℝ) / 16777216)
    (clo := (1193954 : ℝ) / 66903183) (chi := (2 : ℝ)) (by norm_num) (by norm_num)
    hc1 hc2 (by norm_num)
  have heq : gapA ((1/2 : ℝ)^2) ((1/2)^7) ((3/2)^13) ((3/2)^3) c = (32845806909 : ℝ) / 33554432 * c + (-163743171 : ℝ) / 16777216 := by
    rw [gapA_affine]; ring
  rw [heq]; exact h

theorem max3_nonneg_delta4_s4_a1_t11 {c : ℝ} (hc1 : (1193954 : ℝ) / 66903183 ≤ c) (hc2 : c ≤ 2) :
    0 ≤ max (gapA ((1/2 : ℝ)^1) ((1/2)^8) ((3/2)^12) ((3/2)^4) c) (max (gapD ((1/2 : ℝ)^1) ((1/2)^8) ((3/2)^12) ((3/2)^4) c) (gapM ((1/2 : ℝ)^1) ((3/2)^12) ((3/2)^4) ((3/2)^1) c)) := by
  apply le_trans _ (le_max_left _ _)
  have h := affine_nonneg_of_endpoints (p := (21911939775 : ℝ) / 33554432) (q := (-94426945 : ℝ) / 16777216)
    (clo := (1193954 : ℝ) / 66903183) (chi := (2 : ℝ)) (by norm_num) (by norm_num)
    hc1 hc2 (by norm_num)
  have heq : gapA ((1/2 : ℝ)^1) ((1/2)^8) ((3/2)^12) ((3/2)^4) c = (21911939775 : ℝ) / 33554432 * c + (-94426945 : ℝ) / 16777216 := by
    rw [gapA_affine]; ring
  rw [heq]; exact h

end CollatzConjecture.CdeaGap
