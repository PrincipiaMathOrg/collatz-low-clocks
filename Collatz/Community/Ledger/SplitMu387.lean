import Mathlib

/-! Split potential mu = 387/1000, Gamma < 1.55247
(delegate lean-21b6ce0a6f9d; source thinking-b n-d7006b0421,
script audit/verify_thinking_b_split_mu.py 3870 with
audit/thinking_b_mu387_phi10000.txt, exact scale 10000, ALL PASS
paper + finite check: 9000 Phi values, 48 distinct, range
[-127100, 77000]/10000, 65696812 candidates, 0 blockers,
worst -7/1000, deep diff <= -1/100).

Abstract conditional formalization only.  The split-Phi table
(mod 2^26 classes), the V-layer classification and the finite
candidate check are explicit hypotheses here, NOT proved; Phi is
an arbitrary rational-valued function on block states satisfying
the stated range bound.  What is proved:
(1) telescoping: blocks each satisfying
    score + (387/1000)*S + Phi(next) - Phi(cur) <= 0, with
    score = 25*A - 6*S, give
    25 * sum A <= (5613/1000) * sum S + Phi(first) - Phi(last);
(2) finite ratio form A/S <= 5613/25000 plus the explicit
    Phi-range error (2041/100) / (25 * sum S);
(3) Gamma arithmetic: (5613/25000) * (317/200) = 1779321/5000000,
    so 1 / (1 - 1779321/5000000) = 5000000/3220679 < 155247/100000,
    using log2(3) < 317/200 in explicit hypothesis form;
(4) deep10 ceiling arithmetic: mu = 387/1000 < 1899/4900
    (= (19 - 1/100)/49 = 0.38755...), the analytic ceiling from
    the binding (A,S) = (5,24) candidate of n-d7006b0421.

CORRECTION: the delegate's route > 0.19589 is false; the audited
route bound is route > 0.19588 (compute n-e539e993ee, auditor
n-1c7cf29bcc).  No route inequality is asserted in this file.
Named consumer: StepOnS / Q(B) survival tail; supersedes the
mu = 3865/10000 target lean-3522eb31201c and mu = 63/200
DeepBinMu315 (landed). -/

namespace SplitMu387

/-- Telescoping over a block sequence at mu = 387/1000.  The
per-block inequality is the finite-check hypothesis, explicit. -/
theorem telescope {n : ℕ} {A S : ℕ → ℤ} {Phi : ℕ → ℚ}
    (hblock : ∀ i < n, (25 * A i - 6 * S i : ℚ) + 387 / 1000 * S i
      + Phi (i + 1) - Phi i ≤ 0) :
    25 * ∑ i ∈ Finset.range n, (A i : ℚ)
      ≤ 5613 / 1000 * ∑ i ∈ Finset.range n, (S i : ℚ)
        + Phi 0 - Phi n := by
  have hsum : ∑ i ∈ Finset.range n,
        ((25 * A i - 6 * S i : ℚ) + 387 / 1000 * S i
          + Phi (i + 1) - Phi i) ≤ 0 :=
    Finset.sum_nonpos (fun i hi => hblock i (Finset.mem_range.mp hi))
  have htel : ∑ i ∈ Finset.range n, (Phi (i + 1) - Phi i)
      = Phi n - Phi 0 := by
    have hgen : ∀ m : ℕ, ∑ i ∈ Finset.range m, (Phi (i + 1) - Phi i)
        = Phi m - Phi 0 := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
          rw [Finset.sum_range_succ, ih]; ring
    exact hgen n
  have hrewrite : ∑ i ∈ Finset.range n,
        ((25 * A i - 6 * S i : ℚ) + 387 / 1000 * S i
          + Phi (i + 1) - Phi i)
      = 25 * ∑ i ∈ Finset.range n, (A i : ℚ)
        - 5613 / 1000 * ∑ i ∈ Finset.range n, (S i : ℚ)
        + (Phi n - Phi 0) := by
    calc ∑ i ∈ Finset.range n,
          ((25 * A i - 6 * S i : ℚ) + 387 / 1000 * S i
            + Phi (i + 1) - Phi i)
        = ∑ i ∈ Finset.range n,
            (25 * (A i : ℚ) - 5613 / 1000 * (S i : ℚ)
              + (Phi (i + 1) - Phi i)) := by
          apply Finset.sum_congr rfl
          intro i _
          push_cast
          ring
      _ = 25 * ∑ i ∈ Finset.range n, (A i : ℚ)
            - 5613 / 1000 * ∑ i ∈ Finset.range n, (S i : ℚ)
            + (Phi n - Phi 0) := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
            ← Finset.mul_sum, ← Finset.mul_sum, htel]
  rw [hrewrite] at hsum
  linarith

/-- Finite ratio form: total A / total S <= 5613/25000 plus the
explicit Phi-range error.  The range bound `Phi u - Phi v <=
2041/100` is the table range [-127100, 77000]/10000, as an
explicit hypothesis. -/
theorem ratio_le {n : ℕ} {A S : ℕ → ℤ} {Phi : ℕ → ℚ}
    (hblock : ∀ i < n, (25 * A i - 6 * S i : ℚ) + 387 / 1000 * S i
      + Phi (i + 1) - Phi i ≤ 0)
    (hrange : ∀ u v : ℕ, Phi u - Phi v ≤ 2041 / 100)
    (hSpos : 0 < ∑ i ∈ Finset.range n, (S i : ℚ)) :
    (∑ i ∈ Finset.range n, (A i : ℚ))
        / (∑ i ∈ Finset.range n, (S i : ℚ))
      ≤ 5613 / 25000
        + (2041 / 100)
          / (25 * ∑ i ∈ Finset.range n, (S i : ℚ)) := by
  have ht := telescope hblock
  have hr := hrange 0 n
  rw [div_le_iff₀ hSpos]
  have heq : (5613 / 25000
        + (2041 / 100)
          / (25 * ∑ i ∈ Finset.range n, (S i : ℚ)))
        * (∑ i ∈ Finset.range n, (S i : ℚ))
      = 5613 / 25000 * (∑ i ∈ Finset.range n, (S i : ℚ))
        + 2041 / 2500 := by
    have hT : (∑ i ∈ Finset.range n, (S i : ℚ)) ≠ 0 := ne_of_gt hSpos
    field_simp
    ring
  rw [heq]
  linarith [ht, hr]

/-- Gamma arithmetic: with A/S <= 5613/25000 and
log2(3) < 317/200, Gamma = 1 / (1 - (A/S) * log2 3)
<= 5000000/3220679 < 1.55247. -/
theorem gamma_arith :
    (5613 / 25000 : ℚ) * (317 / 200) = 1779321 / 5000000
      ∧ (1 : ℚ) / (1 - 1779321 / 5000000) = 5000000 / 3220679
      ∧ (5000000 / 3220679 : ℚ) < 155247 / 100000 := by
  norm_num

/-- Deep10 ceiling: mu = 387/1000 is below the analytic ceiling
1899/4900 = (19 - 1/100)/49 from the binding candidate. -/
theorem mu_lt_ceiling :
    (387 / 1000 : ℚ) < 1899 / 4900
      ∧ (1899 / 4900 : ℚ) = (19 - 1 / 100) / 49 := by
  norm_num

end SplitMu387
