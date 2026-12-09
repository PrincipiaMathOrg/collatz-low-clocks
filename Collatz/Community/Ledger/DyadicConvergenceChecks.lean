import Collatz.Community.Ledger.FiniteConvergence
import Collatz.Ledger.MixedDescent

/-!
# Exact ordinary-clock transport and odd-only convergence checks

The ordinary Collatz map and the existing checker are unchanged.
-/

namespace CollatzConjecture.DyadicConvergenceChecks

theorem collatzStep_double (n : ℕ) : collatzStep (2 * n) = n := by
  simpa only [pow_one, Function.iterate_one] using iterate_collatzStep_two_pow_mul n 1

theorem hitsOneWithin_double (H n : ℕ) :
    FiniteConvergence.hitsOneWithin (H + 1) (2 * n) =
      FiniteConvergence.hitsOneWithin H n := by
  have hn : 2 * n ≠ 1 := by omega
  simp [FiniteConvergence.hitsOneWithin, hn, collatzStep_double]

theorem hitsOneWithin_pow_two (H j n : ℕ) :
    FiniteConvergence.hitsOneWithin H (2^j * n) =
      if j ≤ H then FiniteConvergence.hitsOneWithin (H - j) n else false := by
  induction j generalizing H with
  | zero => simp
  | succ j ih =>
    have hmul : 2^(j + 1) * n = 2 * (2^j * n) := by rw [pow_succ]; ring
    cases H with
    | zero =>
      have hn : 2 * (2^j * n) ≠ 1 := by omega
      simp [hmul, FiniteConvergence.hitsOneWithin, hn]
    | succ H =>
      rw [hmul, hitsOneWithin_double]
      simpa only [Nat.succ_le_succ_iff, Nat.succ_sub_succ_eq_sub] using ih H

theorem hitsOneWithin_pow_shift (H j n : ℕ) :
    FiniteConvergence.hitsOneWithin (H + j) (2^j * n) =
      FiniteConvergence.hitsOneWithin H n := by
  rw [hitsOneWithin_pow_two, ite_eq_left (show j ≤ H + j by omega), Nat.add_sub_cancel]

theorem hitsOneWithin_early_false {H j n : ℕ} (hHj : H < j) :
    FiniteConvergence.hitsOneWithin H (2^j * n) = false := by
  rw [hitsOneWithin_pow_two, ite_eq_right (by omega : ¬j ≤ H)]

/-- Test only odd starts in an interval; even starts are discharged elsewhere. -/
def oddIntervalCheck (H lo count : ℕ) : Bool :=
  (List.range count).all fun j =>
    decide (Even (lo + j)) || FiniteConvergence.hitsOneWithin H (lo + j)

theorem oddIntervalCheck_spec (H lo count : ℕ) :
    oddIntervalCheck H lo count = true ↔
      ∀ j < count, ¬Even (lo + j) →
        FiniteConvergence.hitsOneWithin H (lo + j) = true := by
  simp only [oddIntervalCheck, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · intro h j hj hodd
    exact (h j hj).resolve_left hodd
  · intro h j hj
    by_cases he : Even (lo + j)
    · exact Or.inl he
    · exact Or.inr (h j hj he)

theorem hitsOneWithin_of_oddIntervalCheck {H lo count n : ℕ}
    (hc : oddIntervalCheck H lo count = true) (hlo : lo ≤ n)
    (hhi : n < lo + count) (hodd : ¬Even n) :
    FiniteConvergence.hitsOneWithin H n = true := by
  have h := (oddIntervalCheck_spec H lo count).mp hc (n - lo) (by omega)
  have hn : lo + (n - lo) = n := by omega
  rw [hn] at h
  exact h hodd

/-- New even starts halve into the old range, so only new odd starts need testing. -/
theorem intervalCheck_extend_by_odds {H B N : ℕ}
    (hBN : B ≤ N) (hNB : N ≤ 2 * B)
    (hbase : FiniteConvergence.intervalCheck H 1 B = true)
    (hodd : oddIntervalCheck H (B + 1) (N - B) = true) :
    FiniteConvergence.intervalCheck (H + 1) 1 N = true := by
  have hbaseHit (n : ℕ) (hn : 0 < n) (hB : n ≤ B) :
      FiniteConvergence.hitsOneWithin H n = true :=
    (FiniteConvergence.hitsOneWithin_spec H n).mpr
      (FiniteConvergence.bounded_hit_of_intervalCheck hbase (by omega) (by omega))
  have hall (n : ℕ) (hn : 0 < n) (hN : n ≤ N) :
      FiniteConvergence.hitsOneWithin (H + 1) n = true := by
    by_cases hB : n ≤ B
    · exact FiniteConvergence.hitsOneWithin_mono (by omega) (hbaseHit n hn hB)
    · by_cases he : Even n
      · obtain ⟨a, ha⟩ := he
        have heq : n = 2 * a := by omega
        have ha0 : 0 < a := by omega
        have haB : a ≤ B := by omega
        rw [heq, hitsOneWithin_double]
        exact hbaseHit a ha0 haB
      · exact FiniteConvergence.hitsOneWithin_mono (by omega)
          (hitsOneWithin_of_oddIntervalCheck hodd (by omega) (by omega) he)
  apply (FiniteConvergence.intervalCheck_spec (H + 1) 1 N).mpr
  intro j hj
  exact (FiniteConvergence.hitsOneWithin_spec (H + 1) (1 + j)).mp
    (hall (1 + j) (by omega) (by omega))

#print axioms collatzStep_double
#print axioms hitsOneWithin_double
#print axioms hitsOneWithin_pow_two
#print axioms hitsOneWithin_pow_shift
#print axioms hitsOneWithin_early_false
#print axioms oddIntervalCheck_spec
#print axioms hitsOneWithin_of_oddIntervalCheck
#print axioms intervalCheck_extend_by_odds

end CollatzConjecture.DyadicConvergenceChecks
