import Mathlib
import Collatz.Community.Ledger.SelectiveQlist
import Collatz.Community.Ledger.SelectiveLowerCollapse

/-!
# Selective cover lower arm funded

Part `lean-050b09019857`, on top of `SelectiveLowerCollapse`.
`lower_arm`: every queried gate `c` at `B = 154 + 144j` satisfies
`1769481 * c < B` under CRT `H ≥ 5` hypotheses.
-/

namespace CollatzConjecture.SelectiveQlist

open TriplingJoint224225Seven (marks)
open TriplingJoint224225SevenInterval (cover)

set_option maxHeartbeats 1600000 in
theorem lower_arm {j : ℕ} (hj256 : j % 256 = 20)
    (ht120 : 2 ^ 120 ∣ 260 + 243 * j)
    (ht6561 : (260 + 243 * j) % 6561 = 17)
    {c : ℕ} (hc : c ∈ Qboth marks cover (154 + 144 * j)) :
    1769481 * c < 154 + 144 * j := by
  obtain ⟨q, rfl⟩ : ∃ q, j = 256 * q + 20 :=
    ⟨j / 256, by clear ht120 ht6561 hc; omega⟩
  obtain ⟨t', ht'⟩ := ht120
  have ht_eq : 5120 + 62208 * q = 2 ^ 120 * t' := by
    linear_combination ht'
  have ht'pos : 1 ≤ t' := by
    clear ht6561 ht' hj256
    rcases Nat.eq_zero_or_pos t' with h | h
    · rw [h, mul_zero] at ht_eq; omega
    · exact h
  have ht6561' : (5120 + 62208 * q) % 6561 = 17 := by
    have e : 260 + 243 * (256 * q + 20) = 5120 + 62208 * q := by ring
    rw [e] at ht6561
    exact ht6561
  have hcollapse : StepC (3034 + 36864 * q) (1 + 3 ^ 58 * 2 ^ 1 * t') :=
    lower_collapse ht_eq ht6561'
  have hB : 154 + 144 * (256 * q + 20) = 3034 + 36864 * q := by ring
  rw [hB] at hc ⊢
  rw [hcollapse.1] at hc
  have hclt : c < 38 * (1 + 3 ^ 58 * 2 ^ 1 * t') := mem_Qboth_cover_lt hc
  -- 1769481 * c < 1769481 * 38 * w₅₆ and 27 * that < 27 * B
  have key : 38 * 1769481 * 27 * 2 * 3 ^ 58 ≤ 13 * 2 ^ 120 := by
    norm_num
  have h27 : 27 * (1769481 * (38 * (1 + 3 ^ 58 * 2 ^ 1 * t'))) <
      27 * (3034 + 36864 * q) := by
    have hB27 : 27 * (3034 + 36864 * q) + 2 = 16 * (2 ^ 120 * t') := by
      linear_combination 16 * ht_eq
    have hLHS : 27 * (1769481 * (38 * (1 + 3 ^ 58 * 2 ^ 1 * t'))) =
        38 * 1769481 * 27 + (38 * 1769481 * 27 * 2 * 3 ^ 58) * t' := by ring
    have hle : (38 * 1769481 * 27 * 2 * 3 ^ 58) * t' ≤ 13 * (2 ^ 120 * t') := by
      have h := Nat.mul_le_mul_right t' key
      have e : (13 * 2 ^ 120) * t' = 13 * (2 ^ 120 * t') := by ring
      rwa [e] at h
    have hbig : 2 ^ 120 ≤ 2 ^ 120 * t' :=
      Nat.le_mul_of_pos_right _ ht'pos
    have hconst : 38 * 1769481 * 27 + 2 < 3 * 2 ^ 120 := by norm_num
    have step1 : (38 * 1769481 * 27 + 2) +
          (38 * 1769481 * 27 * 2 * 3 ^ 58) * t' <
        3 * 2 ^ 120 + 13 * (2 ^ 120 * t') :=
      Nat.add_lt_add_of_lt_of_le hconst hle
    have step2 : 3 * 2 ^ 120 + 13 * (2 ^ 120 * t') ≤
        16 * (2 ^ 120 * t') := by
      clear ht_eq ht6561 ht6561' ht' hj256 hcollapse hc hclt key ht'pos
        hB27 hLHS hle hconst step1
      omega
    have h2 : 27 * (1769481 * (38 * (1 + 3 ^ 58 * 2 ^ 1 * t'))) + 2 <
        27 * (3034 + 36864 * q) + 2 := by
      have e1 : 27 * (1769481 * (38 * (1 + 3 ^ 58 * 2 ^ 1 * t'))) + 2 =
          (38 * 1769481 * 27 + 2) +
            (38 * 1769481 * 27 * 2 * 3 ^ 58) * t' := by
        rw [hLHS]; ring
      rw [e1, hB27]
      exact lt_of_lt_of_le step1 step2
    exact Nat.lt_of_add_lt_add_right h2
  have h1 : 1769481 * c < 1769481 * (38 * (1 + 3 ^ 58 * 2 ^ 1 * t')) :=
    Nat.mul_lt_mul_of_pos_left hclt (by norm_num)
  have h27' : 1769481 * (38 * (1 + 3 ^ 58 * 2 ^ 1 * t')) <
      3034 + 36864 * q :=
    Nat.lt_of_mul_lt_mul_left h27
  exact h1.trans h27'

end CollatzConjecture.SelectiveQlist

#print axioms CollatzConjecture.SelectiveQlist.lower_arm
