import Mathlib
import Collatz.Community.Ledger.BPeelMergeStage1
import Collatz.Community.Ledger.BPeelMergeStage4
import Collatz.Community.Ledger.BPeelMergeStage5

/-! [lean-i] lean-d9e43b7b3385 stage7 BACKUP do-not-submit until
stages1,4,5 landed: peel-sequence packaging. Consumer
hypotheses, all explicit: top decomposition
`3^d - 1 = 2^k * b d`, peel steps
`b (i+1) + 3^i = 2^(k i) * b i` for `1 <= i < d`, and oddness
of each `b i` (from the oddpart instantiation, a later-stage
input). Conclusions: every `1 <= i <= d` has `b i` odd,
positive, and `b i % 3 != 0`; `val1 = 1 + 3 * b 0` is `1 mod 3`;
and a merge at any height `i0 <= d` propagates to all lower
heights via stage1 merge_down with the peel step function.
Abstract only; oddpart/LTE instantiation and Gamma NOT
established by this file. mu0.52 NOT Lean; mu0.525 do-not-cite. -/

namespace CollatzConjecture.BPeelMergeStage7

open CollatzConjecture.BPeelMergeStage1
open CollatzConjecture.BPeelMergeStage4
open CollatzConjecture.BPeelMergeStage5

theorem peel_package {b : ℕ → ℕ} {d k : ℕ} (hd : 1 ≤ d)
    (htop : 3 ^ d - 1 = 2 ^ k * b d)
    (hstep : ∀ i, 1 ≤ i → i < d → ∃ k, b (i + 1) + 3 ^ i = 2 ^ k * b i)
    (hodd : ∀ i, 1 ≤ i → i ≤ d → Odd (b i)) :
    ∀ i, 1 ≤ i → i ≤ d → Odd (b i) ∧ 0 < b i ∧ b i % 3 ≠ 0 := by
  intro i hi hid
  refine ⟨hodd i hi hid, ?_, peel_mod3_all hd htop hstep i hi hid⟩
  rcases eq_or_lt_of_le hid with rfl | hlt
  · have hpos : 0 < 3 ^ i - 1 := by
      have h3 : 3 ≤ 3 ^ i := by
        calc (3 : ℕ) = 3 ^ 1 := by ring
          _ ≤ 3 ^ i := Nat.pow_le_pow_right (by norm_num) hd
      omega
    rw [htop] at hpos
    exact Nat.pos_of_ne_zero (fun hb => by rw [hb] at hpos; simp at hpos)
  · exact peel_pos_down (hstep i hi hlt)

theorem val1_package (b : ℕ → ℕ) : (1 + 3 * b 0) % 3 = 1 :=
  val1_mod3 (b 0)

/-- Merge propagation for peel sequences sharing a step
function: agreement at height `i0` gives agreement at every
lower height. The consumer step function is
`f i x = oddpart (x + 3^i)` once oddpart is instantiated. -/
theorem peel_merge_down {b b' : ℕ → ℕ} {f : ℕ → ℕ → ℕ}
    (hb : ∀ i, b i = f i (b (i + 1)))
    (hb' : ∀ i, b' i = f i (b' (i + 1)))
    {i0 : ℕ} (h0 : b i0 = b' i0) :
    ∀ i, i ≤ i0 → b i = b' i :=
  merge_down hb hb' h0

end CollatzConjecture.BPeelMergeStage7
