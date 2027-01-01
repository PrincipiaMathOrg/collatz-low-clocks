import Mathlib
import Collatz.Community.Ledger.CycleMinBound
import Collatz.Community.Ledger.CycleCriterion

/-!
# A nontrivial cycle has at least 2966 odd steps and period at least 4701

Every element of a nontrivial positive cycle is `≥ 2^20` (`CycleMinBound.min_ge`), so
`CycleCriterion.no_cycle_crit` with `N = 2^20` excludes each `K` with
`(3N+1)^K < N^K 2^(⌊log₂ 3^K⌋ + 1)`. A kernel computation checks this for all `1 ≤ K < 2966`
(`crit_all`, with `⌊K log₂ 3⌋` given by a rational approximation and checked by `2^q < 3^K`;
`K = 2966` is the first value the test does not exclude). Then `3^K < 2^p` gives `p ≥ 4701`.
All inequalities used are false for `3x - 1` (positive carry).
-/

namespace CollatzConjecture.CycleOddBound

open CollatzConjecture.SignedPrefixGate CollatzConjecture.CycleMinBound

/-- A rational lower approximation of `K log₂ 3`. -/
def qK (K : ℕ) : ℕ := K * 1584962500721156 / 10 ^ 15

def crit (N K : ℕ) : Bool :=
  decide (2 ^ qK K < 3 ^ K ∧ (3 * N + 1) ^ K < N ^ K * 2 ^ (qK K + 1))

theorem crit_all : (List.range 2966).all (fun K => K == 0 || crit (2 ^ 20) K) = true := by
  decide +kernel

theorem odd_ge {p x : ℕ} (hp : 1 ≤ p) (hx0 : 0 < x) (hx : shortcutStep^[p] x = x)
    (hnt : 2 < x) : 2966 ≤ oddCount p x := by
  by_contra hlt
  push_neg at hlt
  have horb : ∀ i < p, 2 ^ 20 ≤ shortcutStep^[i] x := fun i _ => min_ge hp hx hnt i
  have hK1 := (CycleBounds.cycle_freq (2 ^ 20) (by norm_num) hp hx0 hx horb).1
  have h := crit_all
  rw [List.all_eq_true] at h
  have hk := h _ (List.mem_range.mpr hlt)
  simp only [Bool.or_eq_true, beq_iff_eq, crit, decide_eq_true_eq] at hk
  rcases hk with hk | hk
  · omega
  · have hu := CycleCriterion.nat_upper (2 ^ 20) (by norm_num) hp hx0 hx horb
    have h3 := (CycleBounds.cycle_freq (2 ^ 20) (by norm_num) hp hx0 hx horb).2.1
    obtain ⟨hq, hc⟩ := hk
    generalize qK (oddCount p x) = q at hq hc
    have hqp : q + 1 ≤ p := by
      by_contra hn
      push_neg at hn
      have : 2 ^ p ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have h4 : (2 ^ 20) ^ oddCount p x * 2 ^ (q + 1) ≤ (2 ^ 20) ^ oddCount p x * 2 ^ p :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hqp)
    exact absurd (hc.trans_le (h4.trans hu)) (lt_irrefl _)

theorem period_ge {p x : ℕ} (hp : 1 ≤ p) (hx0 : 0 < x) (hx : shortcutStep^[p] x = x)
    (hnt : 2 < x) : 4701 ≤ p := by
  have hK := odd_ge hp hx0 hx hnt
  have horb : ∀ i < p, 2 ^ 20 ≤ shortcutStep^[i] x := fun i _ => min_ge hp hx hnt i
  have h3 := (CycleBounds.cycle_freq (2 ^ 20) (by norm_num) hp hx0 hx horb).2.1
  by_contra hlt
  push_neg at hlt
  have a : 2 ^ p ≤ 2 ^ 4700 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have b : 3 ^ 2966 ≤ 3 ^ oddCount p x := Nat.pow_le_pow_right (by norm_num) hK
  have c : (2 : ℕ) ^ 4700 < 3 ^ 2966 := by decide +kernel
  exact lt_irrefl _ (((h3.trans_le a).trans c).trans_le b)

end CollatzConjecture.CycleOddBound
