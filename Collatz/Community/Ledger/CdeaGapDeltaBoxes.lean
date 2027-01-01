import Mathlib
import Collatz.Community.Ledger.CdeaGapBoxBound

/-! [lean-c] Stage8 for lean-febf58d527c2: per-delta finite boxes.
If strict winning holds with d=a+t and t at most the DM-tail bound
for delta=4..9 (t<=11,13,15,17,18,20 respectively; larger t is
excluded once c is at/above the corresponding threshold, stage5),
then s+a<=5,6,6,7,6,6 respectively. The t bound is an explicit
hypothesis here. Full delta=4..9 components NOT established. -/
namespace CollatzConjecture.CdeaGap

theorem box_sa_le {a s t delta N T : ℕ} {c : ℝ}
    (ha : 1 ≤ a) (hdelta : 1 ≤ delta) (hc : 0 < c)
    (hA : gapA ((1 / 2) ^ a) ((1 / 2) ^ (s + delta)) ((3 / 2) ^ (a + t))
      ((3 / 2) ^ s) c < 0)
    (hD : gapD ((1 / 2) ^ a) ((1 / 2) ^ (s + delta)) ((3 / 2) ^ (a + t))
      ((3 / 2) ^ s) c < 0)
    (ht : t ≤ T)
    (hnum : (3 / 4 : ℝ) ^ (N + 1) ≤ (2 : ℝ) ^ delta / (3 / 2) ^ T) :
    s + a ≤ N := by
  have hbox := box_bound_of_gaps_neg ha hdelta hc hA hD
  have hpow : (3 / 2 : ℝ) ^ t ≤ (3 / 2) ^ T :=
    pow_le_pow_right₀ (by norm_num) ht
  have hmono : (2 : ℝ) ^ delta / (3 / 2) ^ T
      ≤ (2 : ℝ) ^ delta / (3 / 2) ^ t := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity) hpow
  by_contra h
  push_neg at h
  have hle : (3 / 4 : ℝ) ^ (s + a) ≤ (3 / 4) ^ (N + 1) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) h
  linarith

theorem box_delta4 {a s t : ℕ} {c : ℝ} (ha : 1 ≤ a) (hc : 0 < c)
    (hA : gapA ((1 / 2) ^ a) ((1 / 2) ^ (s + 4)) ((3 / 2) ^ (a + t))
      ((3 / 2) ^ s) c < 0)
    (hD : gapD ((1 / 2) ^ a) ((1 / 2) ^ (s + 4)) ((3 / 2) ^ (a + t))
      ((3 / 2) ^ s) c < 0) (ht : t ≤ 11) : s + a ≤ 5 :=
  box_sa_le ha (by norm_num) hc hA hD ht (by norm_num)

theorem box_delta5 {a s t : ℕ} {c : ℝ} (ha : 1 ≤ a) (hc : 0 < c)
    (hA : gapA ((1 / 2) ^ a) ((1 / 2) ^ (s + 5)) ((3 / 2) ^ (a + t))
      ((3 / 2) ^ s) c < 0)
    (hD : gapD ((1 / 2) ^ a) ((1 / 2) ^ (s + 5)) ((3 / 2) ^ (a + t))
      ((3 / 2) ^ s) c < 0) (ht : t ≤ 13) : s + a ≤ 6 :=
  box_sa_le ha (by norm_num) hc hA hD ht (by norm_num)

theorem box_delta6 {a s t : ℕ} {c : ℝ} (ha : 1 ≤ a) (hc : 0 < c)
    (hA : gapA ((1 / 2) ^ a) ((1 / 2) ^ (s + 6)) ((3 / 2) ^ (a + t))
      ((3 / 2) ^ s) c < 0)
    (hD : gapD ((1 / 2) ^ a) ((1 / 2) ^ (s + 6)) ((3 / 2) ^ (a + t))
      ((3 / 2) ^ s) c < 0) (ht : t ≤ 15) : s + a ≤ 6 :=
  box_sa_le ha (by norm_num) hc hA hD ht (by norm_num)

theorem box_delta7 {a s t : ℕ} {c : ℝ} (ha : 1 ≤ a) (hc : 0 < c)
    (hA : gapA ((1 / 2) ^ a) ((1 / 2) ^ (s + 7)) ((3 / 2) ^ (a + t))
      ((3 / 2) ^ s) c < 0)
    (hD : gapD ((1 / 2) ^ a) ((1 / 2) ^ (s + 7)) ((3 / 2) ^ (a + t))
      ((3 / 2) ^ s) c < 0) (ht : t ≤ 17) : s + a ≤ 7 :=
  box_sa_le ha (by norm_num) hc hA hD ht (by norm_num)

theorem box_delta8 {a s t : ℕ} {c : ℝ} (ha : 1 ≤ a) (hc : 0 < c)
    (hA : gapA ((1 / 2) ^ a) ((1 / 2) ^ (s + 8)) ((3 / 2) ^ (a + t))
      ((3 / 2) ^ s) c < 0)
    (hD : gapD ((1 / 2) ^ a) ((1 / 2) ^ (s + 8)) ((3 / 2) ^ (a + t))
      ((3 / 2) ^ s) c < 0) (ht : t ≤ 18) : s + a ≤ 6 :=
  box_sa_le ha (by norm_num) hc hA hD ht (by norm_num)

theorem box_delta9 {a s t : ℕ} {c : ℝ} (ha : 1 ≤ a) (hc : 0 < c)
    (hA : gapA ((1 / 2) ^ a) ((1 / 2) ^ (s + 9)) ((3 / 2) ^ (a + t))
      ((3 / 2) ^ s) c < 0)
    (hD : gapD ((1 / 2) ^ a) ((1 / 2) ^ (s + 9)) ((3 / 2) ^ (a + t))
      ((3 / 2) ^ s) c < 0) (ht : t ≤ 20) : s + a ≤ 6 :=
  box_sa_le ha (by norm_num) hc hA hD ht (by norm_num)

end CollatzConjecture.CdeaGap
