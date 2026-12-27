import Collatz.Community.Ledger.CertifiedTargetMargin
import Collatz.Community.Ledger.DescentTwoPow33

/-
Prepared for the Principia Collatz project by Fabian Franz with OpenAI ChatGPT.
SPDX-License-Identifier: Apache-2.0

Apply Sven Ullrich's descent tree to the two-parent test in LocalVisitTests.
The verified range is on starting labels. The larger range is on target lists.
No cutoff is imposed on the visits defining b.
-/

namespace CollatzConjecture.Ceiling.TargetMarginTwoPow33

open Finset Fork Frontier FirstExitPredecessors CertifiedTargetMargin
open scoped Classical

variable {b : ℕ → ℝ} {K R : ℕ}

theorem certify_interval (home : ∀ n : ℕ, 0 < n → n ≤ R → ReachesOne n) :
    Certified R := by
  intro x a
  obtain ⟨m,o,_⟩ := mem_filter.mp a
  rw [mem_range] at m
  exact home x (by omega) (by omega)

/-- Use the width at the actual cutoff, even if a longer interval is known. -/
theorem interval_width (p : DensityList b)
    (home : ∀ n : ℕ, 0 < n → n ≤ R → ReachesOne n) (i : 4 ≤ K) (l : K ≤ 3*R+3) :
    (reduced K : ℝ) * targetExcess K b + b 8 ^ 2 ≤ 0 := by
  exact direct_certified p i (by omega : 1 ≤ (K-1)/3) (by omega)
    (certify_interval (fun x a g => home x a (by omega))) (reduced_width K)

/-- A failure of strict negativity needs a missed odd unit in the short interval. -/
theorem missing_label (p : DensityList b)
    (home : ∀ n : ℕ, 0 < n → n ≤ R → ReachesOne n) (i : 4 ≤ K)
    (bad : 0 ≤ targetExcess K b) :
    ∃ a : ℕ, R < a ∧ 3*a+1 ≤ K ∧ a % 2 = 1 ∧ ¬3 ∣ a ∧ ¬ReachesOne a := by
  have h : ¬ Certified ((K-1)/3) :=
    fun c => (not_lt.mpr bad) (certified_strict p (by omega : 1 ≤ (K-1)/3) (by omega) c)
  unfold Certified at h
  push Not at h
  obtain ⟨a,m,t⟩ := h
  obtain ⟨v,o,u⟩ := mem_filter.mp m
  rw [mem_range] at v
  exact ⟨a,lt_of_not_ge (fun e => t (home a (by omega) e)),by omega,o,u,t⟩

/-- All smaller target lists inherit the estimate at the upper endpoint. -/
theorem prefix_width (p : DensityList b)
    (home : ∀ n : ℕ, 0 < n → n ≤ R → ReachesOne n) (i : 1 ≤ R) (l : K ≤ 3*R+3) :
    (reduced (3*R+3) : ℝ) * targetExcess K b + b 8 ^ 2 ≤ 0 := by
  exact le_trans
    (add_le_add_left (mul_le_mul_of_nonneg_left (excess_mono_list b l) (Nat.cast_nonneg _)) _)
    (interval_width p home (by omega) le_rfl)

theorem through_25769803779 (p : DensityList b) (l : K ≤ 25769803779) :
    2858892840 * targetExcess K b + b 8 ^ 2 ≤ 0 := by
  have h := prefix_width p DescentTwoPow33.reachesOne_le (by decide)
    (show K ≤ 3*2^33+3 from l)
  rw [show reduced (3*2^33+3) = 2858892840 by decide] at h
  exact_mod_cast h

theorem pointwise_margin (p : DensityList b) (i : 4 ≤ K) (l : K ≤ 25769803779) :
    (reduced K : ℝ) * targetExcess K b + b 8 ^ 2 ≤ 0 :=
  interval_width p DescentTwoPow33.reachesOne_le i l

theorem strict_negative (p : DensityList b) (l : K ≤ 25769803779) :
    targetExcess K b < 0 :=
  certified_strict p (by decide : 1 ≤ 2^33) l (certify_interval DescentTwoPow33.reachesOne_le)

end CollatzConjecture.Ceiling.TargetMarginTwoPow33
