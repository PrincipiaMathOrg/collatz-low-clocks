import Mathlib
import Collatz.Community.Ledger.SuffixTauCriterion

/-!
Exact DP instantiation for `SuffixTauCriterion.suffix_terminal_bound`
(part lean-72cfa8f075d2).

Ballot condition in integer form: a prefix of `t` steps with `o` odd
steps from height `18*log2(3/2)` stays nonnegative iff
`(18+o)*log2(3/2) >= t-o`, i.e. `3^(18+o) >= 2^(t+19)`.
The DP below mirrors sg2/suffix.py: even step keeps `o` (checked),
odd step increments `o` (always ballot-feasible from a feasible
prefix, since height increases by `log2(3/2)`).
-/

namespace CollatzConjecture.SuffixTerminalDP

open CollatzConjecture.SuffixTauCriterion

/-- One DP step at time `t` (going to `t+1` steps): counts by odd
count. Even step to odd-count `o` requires `3^(18+o) >= 2^(t+19)`;
odd step from `o-1` is unconditional. -/
def dpStep (t : ℕ) (dp : List ℕ) : List ℕ :=
  (List.range (dp.length + 1)).map (fun o =>
    (if 2 ^ (t + 19) ≤ 3 ^ (18 + o) then dp.getD o 0 else 0)
      + (if o = 0 then 0 else dp.getD (o - 1) 0))

/-- DP after `G` steps from height `18*log2(3/2)`. -/
def dpAfter : ℕ → List ℕ
  | 0 => [1]
  | (G + 1) => dpStep G (dpAfter G)

/-- Exact ballot count: 32554 of 32768 words of length 15. -/
theorem ballot_count_15 : (dpAfter 15).sum = 32554 := by decide +kernel

/-- Missing (non-ballot) count is exactly 214. -/
theorem missing_count_15 : 2 ^ 15 - (dpAfter 15).sum = 214 := by
  rw [ballot_count_15]
  norm_num

/-- Mod-9 class count in `[2^14, 2^15)` is 1820 or 1821. -/
theorem ap_count (a : ℕ) (ha : a < 9) :
    ((Finset.Ico (2 ^ 14) (2 ^ 15)).filter (fun z => z % 9 = a)).card = 1820
      ∨ ((Finset.Ico (2 ^ 14) (2 ^ 15)).filter (fun z => z % 9 = a)).card
        = 1821 := by
  interval_cases a <;> decide +kernel

/-- Completion count lower bound from `W ≥ 1820`, missing `≤ 214`. -/
theorem completion_count_ge {W miss C : ℕ} (hW : 1820 ≤ W)
    (hmiss : miss ≤ 214) (hC : C = W - miss) : 1606 ≤ C := by
  omega

/-- Missing-word norm bound: `w ∈ {0,1}`, at most 214 zeros,
`|ζ|=1` gives `‖Σ (1-w_m) ζ^m‖ ≤ 214`. -/
theorem missing_norm_le {ζ : ℂ} {W : ℕ} {w : ℕ → ℂ}
    (hζ : ‖ζ‖ = 1)
    (hw : ∀ m < W, w m = 0 ∨ w m = 1)
    (hcount : ((Finset.range W).filter (fun m => w m = 0)).card ≤ 214) :
    ‖∑ m ∈ Finset.range W, (1 - w m) * ζ ^ m‖ ≤ 214 := by
  calc ‖∑ m ∈ Finset.range W, (1 - w m) * ζ ^ m‖
      ≤ ∑ m ∈ Finset.range W, ‖(1 - w m) * ζ ^ m‖ := norm_sum_le _ _
    _ = ∑ m ∈ Finset.range W, (if w m = 0 then (1 : ℝ) else 0) := by
        apply Finset.sum_congr rfl
        intro m hm
        rw [Finset.mem_range] at hm
        rcases hw m hm with h0 | h1
        · rw [if_pos h0, h0]
          simp [norm_pow, hζ]
        · rw [if_neg (by rw [h1]; norm_num), h1]
          simp
    _ = ((Finset.range W).filter (fun m => w m = 0)).card := by
        rw [← Finset.sum_filter]
        simp
    _ ≤ 214 := by exact_mod_cast hcount

/-- Assembled terminal bound with DP/AP hypotheses instantiated:
missing count and completion count as explicit numeric hypotheses
supplied by `missing_count_15`, `ap_count`, `completion_count_ge`. -/
theorem suffix_terminal_instantiated {ζ unit H : ℂ} {W C : ℕ} {w : ℕ → ℂ}
    (hζ : ‖ζ‖ = 1) (hpow : ζ ^ 2187 = 1) (hne : ζ ≠ 1)
    (hW : W = 1820 ∨ W = 1821) (hunit : ‖unit‖ = 1)
    (hH : H = unit * (∑ m ∈ Finset.range W, w m * ζ ^ m) / C)
    (hw : ∀ m < W, w m = 0 ∨ w m = 1)
    (hcount : ((Finset.range W).filter (fun m => w m = 0)).card ≤ 214)
    (hC : 1606 ≤ C) :
    ‖H‖ ≤ 0.362 :=
  suffix_terminal_bound hζ hpow hne hW hunit hH
    (missing_norm_le hζ hw hcount) hC

end CollatzConjecture.SuffixTerminalDP
