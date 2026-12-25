import Mathlib
import Collatz.Community.Ledger.BPeelMergeStage2
import Collatz.Community.Ledger.BPeelMergeStage6
import Collatz.Community.Ledger.BPeelMergeStage9

/-! [lean-i] lean-d9e43b7b3385 stage10 BACKUP do-not-submit until
stages2,6,9 landed: `16 ∣ 3^d - 1` for `4 ∣ d`, `d > 0` (dyadic
exponent at least 4, consistent with LTE `2 + v2 d ≥ 4`), plus
the trichotomy package for positive `d`: odd `d` gives exponent
exactly 1 (stage6), `d = 2e` with `e` odd gives exponent exactly
3 (stage9), `4 ∣ d` gives `16 ∣ 3^d - 1`. The exact LTE equality
for `4 ∣ d` is NOT proved here. Abstract only; Gamma NOT
established by this file. mu0.52 paper+finite NOT Lean;
mu0.525 do-not-cite. -/

namespace CollatzConjecture.BPeelMergeStage10

open CollatzConjecture.BPeelMergeStage2
open CollatzConjecture.BPeelMergeStage6
open CollatzConjecture.BPeelMergeStage9

theorem sixteen_dvd_three_pow_four_mul {e : ℕ} (he : 1 ≤ e) :
    16 ∣ 3 ^ (4 * e) - 1 := by
  have h : 3 ^ (4 * e) = 81 ^ e := by
    rw [pow_mul]
    norm_num
  have h81 : (81 : ℕ) ^ e % 16 = 1 := by
    clear h he
    induction e with
    | zero => rfl
    | succ e ih =>
        rw [pow_succ]
        omega
  have hpos : 0 < 3 ^ (4 * e) := by positivity
  omega

theorem three_pow_four_mul_dyadic_exp_ge {e k m : ℕ} (he : 1 ≤ e)
    (hm : Odd m) (h : 3 ^ (4 * e) - 1 = 2 ^ k * m) : 4 ≤ k := by
  by_contra hk
  push_neg at hk
  have h16 := sixteen_dvd_three_pow_four_mul he
  rw [h] at h16
  interval_cases k <;> obtain ⟨c, hc⟩ := h16 <;>
    obtain ⟨u, hu⟩ := hm <;> omega

/-- Trichotomy for positive `d`, packaging stages 6 and 9 with
the `4 ∣ d` divisibility above. -/
theorem three_pow_sub_one_trichotomy {d : ℕ} (hd : 0 < d) :
    (∃ m, Odd m ∧ 3 ^ d - 1 = 2 ^ 1 * m) ∨
    (∃ m, Odd m ∧ 3 ^ d - 1 = 2 ^ 3 * m) ∨
    16 ∣ 3 ^ d - 1 := by
  rcases Nat.even_or_odd d with heven | hodd
  · obtain ⟨e, rfl⟩ := heven
    rcases Nat.even_or_odd e with heven' | hodd'
    · obtain ⟨f, rfl⟩ := heven'
      right; right
      have hf : 1 ≤ f := by omega
      have h := sixteen_dvd_three_pow_four_mul hf
      have heq : f + f + (f + f) = 4 * f := by ring
      rwa [heq]
    · right; left
      have heq : e + e = 2 * e := by ring
      rw [heq]
      exact three_pow_two_mul_odd_sub_one hodd'
  · left
    exact three_pow_odd_sub_one hodd

end CollatzConjecture.BPeelMergeStage10
