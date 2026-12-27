import Mathlib.Tactic

/-!
# f319 rank budget arithmetic

`K = 196609`, `9K = 1769481`, `B = 10 + 144k`.
Same-family gates `#{j ≥ 0 : 10 + 144j < B} = k` (as the
equivalence `10 + 144j < 10 + 144k ↔ j < k`); no integer
`c ≥ 1` with `c * (9K) < B` for `k < 12288`; `c = 1` first
possible at `k = 12288`, `B = 9K + 1 = 1769482`; `B ≡ 1 (mod 9)`,
`9B - 1 ≡ 8 (mod 9)`.  Arithmetic only, no Q(B) claim.
-/

namespace CollatzConjecture.F319RankBudget

theorem nine_K : 9 * 196609 = 1769481 := by norm_num

theorem same_family_iff (j k : ℕ) :
    10 + 144 * j < 10 + 144 * k ↔ j < k := by omega

theorem same_family_count (k : ℕ) :
    (Finset.filter (fun j => 10 + 144 * j < 10 + 144 * k)
      (Finset.range k)).card = k := by
  have : Finset.filter (fun j => 10 + 144 * j < 10 + 144 * k)
      (Finset.range k) = Finset.range k := by
    apply Finset.filter_true_of_mem
    intro j hj
    rw [Finset.mem_range] at hj
    omega
  rw [this, Finset.card_range]

/-- No other gate `c ≥ 1` below the threshold. -/
theorem no_other_gate {c k : ℕ} (hc : 1 ≤ c) (hk : k < 12288) :
    ¬ c * 1769481 < 10 + 144 * k := by
  intro h
  have h1 : 1769481 ≤ c * 1769481 :=
    Nat.le_mul_of_pos_left _ hc
  omega

/-- `c = 1` first at `k = 12288`. -/
theorem first_gate : 10 + 144 * 12288 = 1769482 ∧
    1769482 = 1769481 + 1 ∧ 1 * 1769481 < 10 + 144 * 12288 := by
  norm_num

theorem b_mod9 (k : ℕ) : (10 + 144 * k) % 9 = 1 := by omega

theorem nine_b_sub_one_mod9 (k : ℕ) :
    (9 * (10 + 144 * k) - 1) % 9 = 8 := by omega

end CollatzConjecture.F319RankBudget
