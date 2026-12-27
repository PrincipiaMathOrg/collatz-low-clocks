import Mathlib
import Collatz.Community.Ledger.BPeelMergeStage1
import Collatz.Community.Ledger.BPeelMergeStage3
import Collatz.Community.Ledger.BPeelMergeStage4

/-! [lean-i] lean-d9e43b7b3385 stage5 BACKUP do-not-submit until
stages1,3,4 landed: v3/scaling obstruction in divisibility form
and first-merge-step packaging. Corrected form only: the
clarification on this part records v3(P_i) = -1, not -2, and the
merge iff needs its guard; no unguarded/false form is stated
here. Abstractly: an integer not divisible by 3, or divisible
by 3 but not by 9, cannot equal 9 * Q; rationally O / 9 != Q
under the same hypothesis. First merge step: peel sums
b (i+1) + 3^i and b' (i+1) + 3^i with dyadic decompositions
have equal odd parts iff one sum is a dyadic multiple of the
other (stage3 merge_iff applied to the sums). Positivity
propagates down a peel step. Abstract only; oddpart/LTE
instantiation and Gamma NOT established by this file.
mu0.52 paper+finite NOT Lean; mu0.525 do-not-cite. -/

namespace CollatzConjecture.BPeelMergeStage5

open CollatzConjecture.BPeelMergeStage3
open CollatzConjecture.BPeelMergeStage4

theorem not_eq_nine_mul_of_not_dvd_three {O : ℕ} (hO : ¬ 3 ∣ O) :
    ¬ ∃ Q, O = 9 * Q := by
  rintro ⟨Q, rfl⟩
  exact hO ⟨3 * Q, by ring⟩

theorem not_eq_nine_mul_of_dvd_three_not_nine {O : ℕ}
    (h9 : ¬ 9 ∣ O) : ¬ ∃ Q, O = 9 * Q := by
  rintro ⟨Q, rfl⟩
  exact h9 ⟨Q, rfl⟩

theorem rat_div_nine_ne_of_not_dvd_three {O Q : ℕ}
    (hO : ¬ 3 ∣ O) : (O : ℚ) / 9 ≠ Q := by
  intro h
  rw [div_eq_iff (by norm_num : (9 : ℚ) ≠ 0)] at h
  have hOQ : O = 9 * Q := by
    have h' : (O : ℚ) = 9 * Q := by linarith [h]
    exact_mod_cast h'
  exact not_eq_nine_mul_of_not_dvd_three hO ⟨Q, hOQ⟩

theorem rat_div_nine_ne_of_mod9 {O Q : ℕ} (hO : O % 9 ≠ 0) :
    (O : ℚ) / 9 ≠ Q := by
  intro h
  rw [div_eq_iff (by norm_num : (9 : ℚ) ≠ 0)] at h
  have hOQ : O = 9 * Q := by
    have h' : (O : ℚ) = 9 * Q := by linarith [h]
    exact_mod_cast h'
  exact not_nine_mul_of_mod9 hO ⟨Q, hOQ⟩

/-- First merge step, packaged: peel sums at height `i` with
dyadic decompositions into odd parts `m, n` have `m = n` iff
one sum is a dyadic multiple of the other. This is the guarded
merge criterion form; equality of the odd parts then feeds
stage1 merge_down for all lower heights. -/
theorem first_merge_step_iff {b b' : ℕ → ℕ} {i a c m n : ℕ}
    (hm : Odd m) (hn : Odd n)
    (hx : b (i + 1) + 3 ^ i = 2 ^ a * m)
    (hy : b' (i + 1) + 3 ^ i = 2 ^ c * n) :
    m = n ↔ (∃ k, b (i + 1) + 3 ^ i = 2 ^ k * (b' (i + 1) + 3 ^ i))
      ∨ (∃ k, b' (i + 1) + 3 ^ i = 2 ^ k * (b (i + 1) + 3 ^ i)) :=
  merge_iff hm hn hx hy

theorem peel_pos_down {b : ℕ → ℕ} {i : ℕ}
    (hstep : ∃ k, b (i + 1) + 3 ^ i = 2 ^ k * b i) :
    0 < b i := by
  obtain ⟨k, hk⟩ := hstep
  have hpos : 0 < b (i + 1) + 3 ^ i := by positivity
  rw [hk] at hpos
  exact Nat.pos_of_ne_zero (fun hb => by rw [hb] at hpos; simp at hpos)

theorem peel_odd_pos_of_decomp {b : ℕ → ℕ} {i k : ℕ}
    (hstep : b (i + 1) + 3 ^ i = 2 ^ k * b i) (hodd : Odd (b i)) :
    Odd (b i) ∧ 0 < b i :=
  ⟨hodd, peel_pos_down ⟨k, hstep⟩⟩

end CollatzConjecture.BPeelMergeStage5
