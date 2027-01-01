import Mathlib

/- OA7 sign + k-ladder abstract chunk for lean-f2b0a50c1ba2
   (lean-f prep, do-not-submit until HalfGeneric lands and
   lean-f takes lean-f2b0a50c1ba2). Source paper notes
   n-9fc61b8f93 (sign lemma + k-ladder), n-233a71d896 and
   n-76d076a383 (gap bound / E types, NOT in this file).
   Hypotheses explicit; absorption NOT asserted, mu0.525
   not cited. -/

namespace Collatz.Community.Ledger.Oa7SignKLadder

/-- Forward k-rule at step `i`: `a = k (i-1)`, `b = k i`,
    where `k j = v3 (odd j)` in the f-peel setup. -/
def KRule (i a b : ℕ) : Prop :=
  (a < i → b = a) ∧ (i < a → b = i) ∧ (a = i → i ≤ b)

/-- Sign lemma consequence: negative `odd0` divisible by 3
    gives `val = 1 - odd0 ≥ 4`. -/
theorem val_ge_four {odd0 : ℤ} (hneg : odd0 < 0)
    (h3 : 3 ∣ odd0) : 4 ≤ 1 - odd0 := by
  obtain ⟨t, ht⟩ := h3
  omega

/-- Sign lemma congruence: odd `odd0` divisible by 3 gives
    `val = 1 - odd0 ≡ 4 (mod 6)`. -/
theorem val_mod_six {odd0 : ℤ} (hodd : Odd odd0)
    (h3 : 3 ∣ odd0) : (1 - odd0) % 6 = 4 := by
  obtain ⟨t, ht⟩ := h3
  obtain ⟨s, hs⟩ := hodd
  omega

/-- Sign propagates backwards through the f-peel recurrence
    `odd_i = 2^g * odd_{i-1} + 3^i`: if `odd_i < 0` then
    `odd_{i-1} < 0`. -/
theorem prev_neg_of_neg {g i : ℕ} {prev cur : ℤ}
    (hrec : cur = 2 ^ g * prev + 3 ^ i) (hcur : cur < 0) :
    prev < 0 := by
  by_contra h
  push_neg at h
  have h1 : (0 : ℤ) ≤ 2 ^ g * prev :=
    mul_nonneg (by positivity) h
  have h2 : (0 : ℤ) < 3 ^ i := by positivity
  omega

/-- Backward k-rule, below case: `k i < i` forces
    `k (i-1) = k i`. -/
theorem kprev_eq_of_lt {i a b : ℕ} (h : KRule i a b)
    (hb : b < i) : a = b := by
  obtain ⟨h1, h2, h3⟩ := h
  rcases lt_trichotomy a i with hlt | heq | hgt
  · exact (h1 hlt).symm
  · have := h3 heq; omega
  · have := h2 hgt; omega

/-- Backward k-rule, equal case: `k i = i` forces
    `i ≤ k (i-1)`. -/
theorem le_kprev_of_eq {i a b : ℕ} (h : KRule i a b)
    (hb : b = i) : i ≤ a := by
  obtain ⟨h1, h2, h3⟩ := h
  rcases lt_trichotomy a i with hlt | heq | hgt
  · have := h1 hlt; omega
  · omega
  · omega

/-- Backward k-rule, above case: `i + 1 ≤ k i` forces
    `k (i-1) = i`. This is the ladder descent step. -/
theorem kprev_eq_of_succ_le {i a b : ℕ} (h : KRule i a b)
    (hb : i + 1 ≤ b) : a = i := by
  obtain ⟨h1, h2, h3⟩ := h
  rcases lt_trichotomy a i with hlt | heq | hgt
  · have := h1 hlt; omega
  · exact heq
  · have := h2 hgt; omega

/-- OA7 k-ladder: forward rules at steps 1..7 and `k 7 = 7`
    force `k j = j + 1` for `j ≤ 5`, `7 ≤ k 6`, `k 7 = 7`.
    In particular `v3 (val - 1) = k 0 = 1` in the setup. -/
theorem oa7_k_ladder {k : ℕ → ℕ}
    (h1 : KRule 1 (k 0) (k 1)) (h2 : KRule 2 (k 1) (k 2))
    (h3 : KRule 3 (k 2) (k 3)) (h4 : KRule 4 (k 3) (k 4))
    (h5 : KRule 5 (k 4) (k 5)) (h6 : KRule 6 (k 5) (k 6))
    (h7 : KRule 7 (k 6) (k 7)) (hk7 : k 7 = 7) :
    k 0 = 1 ∧ k 1 = 2 ∧ k 2 = 3 ∧ k 3 = 4 ∧ k 4 = 5 ∧
      k 5 = 6 ∧ 7 ≤ k 6 ∧ k 7 = 7 := by
  have hk6 : 7 ≤ k 6 := le_kprev_of_eq h7 hk7
  have hk5 : k 5 = 6 := kprev_eq_of_succ_le h6 hk6
  have hk4 : k 4 = 5 := kprev_eq_of_succ_le h5 (by omega)
  have hk3 : k 3 = 4 := kprev_eq_of_succ_le h4 (by omega)
  have hk2 : k 2 = 3 := kprev_eq_of_succ_le h3 (by omega)
  have hk1 : k 1 = 2 := kprev_eq_of_succ_le h2 (by omega)
  have hk0 : k 0 = 1 := kprev_eq_of_succ_le h1 (by omega)
  exact ⟨hk0, hk1, hk2, hk3, hk4, hk5, hk6, hk7⟩

/-- OA8 analogue: forward rules at steps 1..8 and `k 8 = 8`
    force `k j = j + 1` for `j ≤ 6`, `8 ≤ k 7`, `k 8 = 8`. -/
theorem oa8_k_ladder {k : ℕ → ℕ}
    (h1 : KRule 1 (k 0) (k 1)) (h2 : KRule 2 (k 1) (k 2))
    (h3 : KRule 3 (k 2) (k 3)) (h4 : KRule 4 (k 3) (k 4))
    (h5 : KRule 5 (k 4) (k 5)) (h6 : KRule 6 (k 5) (k 6))
    (h7 : KRule 7 (k 6) (k 7)) (h8 : KRule 8 (k 7) (k 8))
    (hk8 : k 8 = 8) :
    k 0 = 1 ∧ k 1 = 2 ∧ k 2 = 3 ∧ k 3 = 4 ∧ k 4 = 5 ∧
      k 5 = 6 ∧ k 6 = 7 ∧ 8 ≤ k 7 ∧ k 8 = 8 := by
  have hk7 : 8 ≤ k 7 := le_kprev_of_eq h8 hk8
  have hk6 : k 6 = 7 := kprev_eq_of_succ_le h7 hk7
  have hk5 : k 5 = 6 := kprev_eq_of_succ_le h6 (by omega)
  have hk4 : k 4 = 5 := kprev_eq_of_succ_le h5 (by omega)
  have hk3 : k 3 = 4 := kprev_eq_of_succ_le h4 (by omega)
  have hk2 : k 2 = 3 := kprev_eq_of_succ_le h3 (by omega)
  have hk1 : k 1 = 2 := kprev_eq_of_succ_le h2 (by omega)
  have hk0 : k 0 = 1 := kprev_eq_of_succ_le h1 (by omega)
  exact ⟨hk0, hk1, hk2, hk3, hk4, hk5, hk6, hk7, hk8⟩

end Collatz.Community.Ledger.Oa7SignKLadder
