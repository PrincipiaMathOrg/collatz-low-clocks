import Mathlib
import Collatz.Community.Ledger.DelayedJumpNormalForm
import Collatz.Community.Ledger.DelayedJumpBlocks
import Collatz.Community.Ledger.CycleWordBridge

/-!
# The delayed-jump family: one object for Theorems A and B

Formalization of a paper result: it connects the two halves of Theorems A and B of Dingus174's note
n-a7b4441d80 (for @mali), on the slope-1/2 delayed-jump family of Theorem S / Prop. C
(n-d0ae4bd635).

* `prefix_sum`: the halving times of the block word `replicate (2c+1) 1 ++ blocks b n`
  (`DelayedJumpBlocks`), i.e. its prefix sums `(w.take j).sum`, are exactly the halving times
  `sDelay c n b j` of `DelayedJumpNormalForm`, for every `j ≤ 2c + 1 + 2n`.
* `cycle_normal_form_and_blocks`: a cycle word (`AffineWord w x x`, ledger's `CycleFormula`) of
  length `K` that starts with the block word of `b` and whose later halving times are the base ones
  satisfies, for the same `b`, both the 9/8 block chain of `DelayedJumpBlocks.cycle_blocks`
  (Theorem B, integrality) and the normal form
  `wordNumerator w = N_0 - U R_b` of `DelayedJumpNormalForm.normal_form_int` (Theorem A), together
  with the cycle equation `(2^S - 3^K) x = wordNumerator w`.

The word numerator is turned into the halving-time sum by @svenullrich's
`CycleWordBridge.wordNumerator_eq_sum`. Collatz is not proved and `noNontrivialCycle` is not
discharged.
-/

namespace CollatzConjecture.DelayedJumpBridge

open Finset DelayedJumpNormalForm DelayedJumpBlocks

/-- Prefix sums of a concatenation. -/
theorem sum_take_append (u v : List ℕ) (j : ℕ) :
    ((u ++ v).take j).sum =
      if j ≤ u.length then (u.take j).sum else u.sum + (v.take (j - u.length)).sum := by
  induction u generalizing j with
  | nil =>
    simp only [List.nil_append, List.length_nil, Nat.sub_zero, List.take_nil, List.sum_nil,
      zero_add]
    split_ifs with h
    · rw [Nat.le_zero.mp h]
      simp
    · rfl
  | cons a u ih =>
    cases j with
    | zero => simp
    | succ j =>
      rw [List.cons_append, List.take_succ_cons, List.sum_cons, ih, List.length_cons,
        List.take_succ_cons, List.sum_cons]
      by_cases hj : j ≤ u.length
      · rw [if_pos hj, if_pos (show j + 1 ≤ u.length + 1 by omega)]
      · rw [if_neg hj, if_neg (show ¬ (j + 1 ≤ u.length + 1) by omega),
          show j + 1 - (u.length + 1) = j - u.length by omega]
        try simp only [List.sum_cons]
        all_goals omega

theorem length_pair (e : ℕ) : (pair e).length = 2 := by
  unfold pair
  split_ifs <;> rfl

theorem length_blocks (b : ℕ → ℕ) : ∀ n, (blocks b n).length = 2 * n
  | 0 => rfl
  | n + 1 => by
    show (blocks b n ++ pair (b (n + 1))).length = 2 * (n + 1)
    rw [List.length_append, length_blocks b n, length_pair]
    ring

theorem length_word (c n : ℕ) (b : ℕ → ℕ) :
    (List.replicate (2 * c + 1) 1 ++ blocks b n).length = 2 * c + 1 + 2 * n := by
  rw [List.length_append, List.length_replicate, length_blocks]

theorem sDelay_eq (c n : ℕ) (b : ℕ → ℕ) (j : ℕ) :
    sDelay c n b j = j + (j - 2 * c) / 2 -
      (if 2 * c + 2 ≤ j ∧ j ≤ 2 * c + 2 * n ∧ j % 2 = 0 then b ((j - 2 * c) / 2) else 0) := rfl

/-- **The block word has the halving times `sDelay`.** -/
theorem prefix_sum (c : ℕ) (b : ℕ → ℕ) (hb : ∀ k, b k ≤ 1) :
    ∀ n j, j ≤ 2 * c + 1 + 2 * n →
      ((List.replicate (2 * c + 1) 1 ++ blocks b n).take j).sum = sDelay c n b j := by
  intro n
  induction n with
  | zero =>
    intro j hj
    have e : (List.replicate (2 * c + 1) 1 ++ blocks b 0) = List.replicate (2 * c + 1) 1 := by
      show List.replicate (2 * c + 1) 1 ++ [] = _
      rw [List.append_nil]
    rw [e, List.take_replicate, List.sum_replicate, smul_eq_mul, mul_one, sDelay_eq,
      if_neg (show ¬ (2 * c + 2 ≤ j ∧ j ≤ 2 * c + 2 * 0 ∧ j % 2 = 0) by omega)]
    omega
  | succ n ih =>
    intro j hj
    have e : (List.replicate (2 * c + 1) 1 ++ blocks b (n + 1)) =
        (List.replicate (2 * c + 1) 1 ++ blocks b n) ++ pair (b (n + 1)) := by
      show List.replicate (2 * c + 1) 1 ++ (blocks b n ++ pair (b (n + 1))) = _
      rw [List.append_assoc]
    rw [e, sum_take_append, length_word]
    by_cases hj1 : j ≤ 2 * c + 1 + 2 * n
    · rw [if_pos hj1, ih j hj1]
      unfold sDelay
      rw [delay_succ_ne b (show j ≠ 2 * c + 2 * (n + 1) by omega)]
    · rw [if_neg hj1]
      have hW : (List.replicate (2 * c + 1) 1 ++ blocks b n).sum = 2 * c + 1 + 3 * n := by
        have h := ih (2 * c + 1 + 2 * n) le_rfl
        rw [← length_word c n b, List.take_length, length_word, sDelay_eq,
          if_neg (show ¬ (2 * c + 2 ≤ 2 * c + 1 + 2 * n ∧ 2 * c + 1 + 2 * n ≤ 2 * c + 2 * n ∧
            (2 * c + 1 + 2 * n) % 2 = 0) by omega)] at h
        rw [h]
        omega
      rw [hW]
      have hb1 := hb (n + 1)
      rcases (show j = 2 * c + 2 * (n + 1) ∨ j = 2 * c + 2 * (n + 1) + 1 by omega) with hjv | hjv
      · obtain ⟨hd1, -⟩ := delay_succ_eq c n b
        unfold sDelay
        rw [hjv, hd1, sBase_jump, show 2 * c + 2 * (n + 1) - (2 * c + 1 + 2 * n) = 1 by omega]
        unfold pair
        by_cases h1 : b (n + 1) = 1
        · rw [if_pos h1, h1]
          simp
          omega
        · rw [if_neg h1, show b (n + 1) = 0 by omega]
          simp
          omega
      · rw [hjv, sDelay_eq, if_neg (show ¬ (2 * c + 2 ≤ 2 * c + 2 * (n + 1) + 1 ∧
            2 * c + 2 * (n + 1) + 1 ≤ 2 * c + 2 * (n + 1) ∧
            (2 * c + 2 * (n + 1) + 1) % 2 = 0) by omega),
          show 2 * c + 2 * (n + 1) + 1 - (2 * c + 1 + 2 * n) = 2 by omega]
        unfold pair
        by_cases h1 : b (n + 1) = 1
        · rw [if_pos h1]
          simp
          omega
        · rw [if_neg h1]
          simp
          omega

/-- **Theorems A and B for one cycle word.** A cycle word `w` of length `K` that starts with the
block word of `b` (`2c + 1` gaps `1`, then the pairs) and has the base halving times
`s_j = j + ⌊(j - 2c)/2⌋` after the last pair satisfies, for the same `b`: the 9/8 block chain
(Theorem B), the normal form `wordNumerator w = N_0 - U R_b` (Theorem A), and the cycle equation
`(2^S - 3^K) x = wordNumerator w` with `S = w.sum`. -/
theorem cycle_normal_form_and_blocks {c n K : ℕ} (b : ℕ → ℕ) (hb : ∀ k, b k ≤ 1)
    {t : List ℕ} {x : ℕ}
    (h : AffineWord (List.replicate (2 * c + 1) 1 ++ blocks b n ++ t) x x)
    (hlen : (List.replicate (2 * c + 1) 1 ++ blocks b n ++ t).length = K)
    (htail : ∀ j, 2 * c + 1 + 2 * n < j → j < K →
      ((List.replicate (2 * c + 1) 1 ++ blocks b n ++ t).take j).sum = sBase c j) :
    (∃ u : ℕ → ℕ, 0 < u 0 ∧ 2 ^ (2 * c + 1) ∣ x + 1 ∧
      2 ^ (2 * c + 1) * (u 0 + 1) = 3 ^ (2 * c + 1) * (x + 1) ∧
      ∀ k < n, 8 * u (k + 1) = 9 * u k + bconst (b (k + 1)) ∧
        u k % 8 = (if b (k + 1) = 1 then 3 else 1)) ∧
    (wordNumerator (List.replicate (2 * c + 1) 1 ++ blocks b n ++ t) : ℤ) =
      bigN K (sBase c) - bigU K c n * bigR n b ∧
    cycleDenominator (List.replicate (2 * c + 1) 1 ++ blocks b n ++ t) * (x : ℤ) =
      wordNumerator (List.replicate (2 * c + 1) 1 ++ blocks b n ++ t) := by
  set w := List.replicate (2 * c + 1) 1 ++ blocks b n ++ t with hw
  have hK : 2 * c + 2 * n + 1 ≤ K := by
    rw [← hlen, hw, List.length_append, length_word]
    omega
  refine ⟨cycle_blocks b hb h, ?_, ?_⟩
  · have hnum : wordNumerator w = bigN K (sDelay c n b) := by
      rw [CycleWordBridge.wordNumerator_eq_sum, hlen]
      unfold bigN
      refine sum_congr rfl (fun j hj => ?_)
      have hjK := mem_range.mp hj
      congr 2
      by_cases hj1 : j ≤ 2 * c + 1 + 2 * n
      · rw [hw, sum_take_append, length_word, if_pos hj1]
        exact prefix_sum c b hb n j hj1
      · rw [htail j (by omega) hjK, sDelay_eq,
          if_neg (show ¬ (2 * c + 2 ≤ j ∧ j ≤ 2 * c + 2 * n ∧ j % 2 = 0) by omega)]
        rfl
    rw [hnum]
    exact normal_form_int b hb hK
  · have hf := affineWord_formula h
    have hd : cycleDenominator w = (2 : ℤ) ^ w.sum - (3 : ℤ) ^ w.length := rfl
    have hf' : ((2 ^ w.sum * x : ℕ) : ℤ) = ((3 ^ w.length * x + wordNumerator w : ℕ) : ℤ) := by
      rw [hf]
    push_cast at hf'
    rw [hd]
    linarith

end CollatzConjecture.DelayedJumpBridge
