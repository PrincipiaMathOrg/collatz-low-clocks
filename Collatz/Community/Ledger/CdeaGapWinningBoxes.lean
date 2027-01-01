import Mathlib
import Collatz.Community.Ledger.CdeaGapDeltaBoxes
import Collatz.Community.Ledger.CdeaGapTailCbound

/-! [lean-c] Stage9 for lean-febf58d527c2: full finite box per delta.
Strict winning (all three gaps negative) with c at/above the
delta=4..9 threshold forces t=d-a and s+a into the explicit finite
boxes (t,s+a) <= (11,5),(13,6),(15,6),(17,7),(18,6),(20,6).
Threshold identification is an explicit hypothesis (clo <= c).
Full delta=4..9 components / winning-set equality NOT established. -/
namespace CollatzConjecture.CdeaGap

theorem winning_box {a s t delta N T E : ℕ} {c clo : ℝ}
    (ha : 1 ≤ a) (hdelta : 1 ≤ delta) (hc : 0 < c)
    (hclo : 0 < clo) (hcle : clo ≤ c) (hE : E = T + 1)
    (htail : (clo + 2) / clo ≤ (3 / 2 : ℝ) ^ E)
    (hnum : (3 / 4 : ℝ) ^ (N + 1) ≤ (2 : ℝ) ^ delta / (3 / 2) ^ T)
    (hA : gapA ((1 / 2) ^ a) ((1 / 2) ^ (s + delta)) ((3 / 2) ^ (a + t))
      ((3 / 2) ^ s) c < 0)
    (hD : gapD ((1 / 2) ^ a) ((1 / 2) ^ (s + delta)) ((3 / 2) ^ (a + t))
      ((3 / 2) ^ s) c < 0)
    (hM : gapM ((1 / 2) ^ a) ((3 / 2) ^ (a + t)) ((3 / 2) ^ s)
      ((3 / 2) ^ a) c < 0) :
    t ≤ T ∧ s + a ≤ N := by
  have ht : t ≤ T := by
    by_contra h
    push_neg at h
    have hEt : E ≤ t := by omega
    have hMnn := gapM_nonneg_of_cbound (a := a) (d := a + t) (s := s)
      ha hclo hcle (Nat.le_add_right a t) (by
        rw [Nat.add_sub_cancel_left]
        exact le_trans htail (pow_le_pow_right₀ (by norm_num) hEt))
    linarith
  exact ⟨ht, box_sa_le ha hdelta hc hA hD ht hnum⟩

theorem winning_box_delta4 {a s t : ℕ} {c : ℝ} (ha : 1 ≤ a)
    (hc : 0 < c) (hcle : (1193954 / 66903183 : ℝ) ≤ c)
    (hA : gapA ((1 / 2) ^ a) ((1 / 2) ^ (s + 4)) ((3 / 2) ^ (a + t))
      ((3 / 2) ^ s) c < 0)
    (hD : gapD ((1 / 2) ^ a) ((1 / 2) ^ (s + 4)) ((3 / 2) ^ (a + t))
      ((3 / 2) ^ s) c < 0)
    (hM : gapM ((1 / 2) ^ a) ((3 / 2) ^ (a + t)) ((3 / 2) ^ s)
      ((3 / 2) ^ a) c < 0) :
    t ≤ 11 ∧ s + a ≤ 5 := by
  obtain ⟨h4, h5, h6, h7, h8, h9⟩ := tail_exponents_thr4_9
  exact winning_box ha (by norm_num) hc (by norm_num) hcle rfl h4
    (by norm_num) hA hD hM

theorem winning_box_delta5 {a s t : ℕ} {c : ℝ} (ha : 1 ≤ a)
    (hc : 0 < c) (hcle : (8192 / 949221 : ℝ) ≤ c)
    (hA : gapA ((1 / 2) ^ a) ((1 / 2) ^ (s + 5)) ((3 / 2) ^ (a + t))
      ((3 / 2) ^ s) c < 0)
    (hD : gapD ((1 / 2) ^ a) ((1 / 2) ^ (s + 5)) ((3 / 2) ^ (a + t))
      ((3 / 2) ^ s) c < 0)
    (hM : gapM ((1 / 2) ^ a) ((3 / 2) ^ (a + t)) ((3 / 2) ^ s)
      ((3 / 2) ^ a) c < 0) :
    t ≤ 13 ∧ s + a ≤ 6 := by
  obtain ⟨h4, h5, h6, h7, h8, h9⟩ := tail_exponents_thr4_9
  exact winning_box ha (by norm_num) hc (by norm_num) hcle rfl h5
    (by norm_num) hA hD hM

theorem winning_box_delta6 {a s t : ℕ} {c : ℝ} (ha : 1 ≤ a)
    (hc : 0 < c) (hcle : (32768 / 8579853 : ℝ) ≤ c)
    (hA : gapA ((1 / 2) ^ a) ((1 / 2) ^ (s + 6)) ((3 / 2) ^ (a + t))
      ((3 / 2) ^ s) c < 0)
    (hD : gapD ((1 / 2) ^ a) ((1 / 2) ^ (s + 6)) ((3 / 2) ^ (a + t))
      ((3 / 2) ^ s) c < 0)
    (hM : gapM ((1 / 2) ^ a) ((3 / 2) ^ (a + t)) ((3 / 2) ^ s)
      ((3 / 2) ^ a) c < 0) :
    t ≤ 15 ∧ s + a ≤ 6 := by
  obtain ⟨h4, h5, h6, h7, h8, h9⟩ := tail_exponents_thr4_9
  exact winning_box ha (by norm_num) hc (by norm_num) hcle rfl h6
    (by norm_num) hA hD hM

theorem winning_box_delta7 {a s t : ℕ} {c : ℝ} (ha : 1 ≤ a)
    (hc : 0 < c) (hcle : (131072 / 77366133 : ℝ) ≤ c)
    (hA : gapA ((1 / 2) ^ a) ((1 / 2) ^ (s + 7)) ((3 / 2) ^ (a + t))
      ((3 / 2) ^ s) c < 0)
    (hD : gapD ((1 / 2) ^ a) ((1 / 2) ^ (s + 7)) ((3 / 2) ^ (a + t))
      ((3 / 2) ^ s) c < 0)
    (hM : gapM ((1 / 2) ^ a) ((3 / 2) ^ (a + t)) ((3 / 2) ^ s)
      ((3 / 2) ^ a) c < 0) :
    t ≤ 17 ∧ s + a ≤ 7 := by
  obtain ⟨h4, h5, h6, h7, h8, h9⟩ := tail_exponents_thr4_9
  exact winning_box ha (by norm_num) hc (by norm_num) hcle rfl h7
    (by norm_num) hA hD hM

theorem winning_box_delta8 {a s t : ℕ} {c : ℝ} (ha : 1 ≤ a)
    (hc : 0 < c) (hcle : (2592958390 / 2377941263397 : ℝ) ≤ c)
    (hA : gapA ((1 / 2) ^ a) ((1 / 2) ^ (s + 8)) ((3 / 2) ^ (a + t))
      ((3 / 2) ^ s) c < 0)
    (hD : gapD ((1 / 2) ^ a) ((1 / 2) ^ (s + 8)) ((3 / 2) ^ (a + t))
      ((3 / 2) ^ s) c < 0)
    (hM : gapM ((1 / 2) ^ a) ((3 / 2) ^ (a + t)) ((3 / 2) ^ s)
      ((3 / 2) ^ a) c < 0) :
    t ≤ 18 ∧ s + a ≤ 6 := by
  obtain ⟨h4, h5, h6, h7, h8, h9⟩ := tail_exponents_thr4_9
  exact winning_box ha (by norm_num) hc (by norm_num) hcle rfl h8
    (by norm_num) hA hD hM

theorem winning_box_delta9 {a s t : ℕ} {c : ℝ} (ha : 1 ≤ a)
    (hc : 0 < c) (hcle : (5242880 / 10455634611 : ℝ) ≤ c)
    (hA : gapA ((1 / 2) ^ a) ((1 / 2) ^ (s + 9)) ((3 / 2) ^ (a + t))
      ((3 / 2) ^ s) c < 0)
    (hD : gapD ((1 / 2) ^ a) ((1 / 2) ^ (s + 9)) ((3 / 2) ^ (a + t))
      ((3 / 2) ^ s) c < 0)
    (hM : gapM ((1 / 2) ^ a) ((3 / 2) ^ (a + t)) ((3 / 2) ^ s)
      ((3 / 2) ^ a) c < 0) :
    t ≤ 20 ∧ s + a ≤ 6 := by
  obtain ⟨h4, h5, h6, h7, h8, h9⟩ := tail_exponents_thr4_9
  exact winning_box ha (by norm_num) hc (by norm_num) hcle rfl h9
    (by norm_num) hA hD hM

end CollatzConjecture.CdeaGap
