import Mathlib

/-! Split potential mu = 2/5, Gamma < 1.55049
(delegate lean-48a8f27b6e44; source thinking-b n-5137ebd65c,
script audit/verify_thinking_b_mu400.py with
audit/thinking_b_mu400_phi10000.txt, exact scale 10000, paper +
finite check: 45970 Phi values, 73 distinct, range
[-126500, 77000]/10000; listed 45940 starts, 100387996
candidates, worst -0.10; subclass 396610 starts, 146594188
candidates, worst -0.09; analytic deep diff <= -0.01).

Abstract conditional formalization only.  The split-Phi table
(mod 2^26 classes: 14 deep + 8986 listed + 36954 V-13 +
deep10/11/12 Bellman subclasses + 532 fail-start raise codes),
the V-layer classification and the finite candidate checks are
explicit hypotheses here, NOT proved; Phi is an arbitrary
rational-valued function on block states satisfying the stated
range bound.  What is proved:
(1) telescoping: blocks each satisfying
    score + (2/5)*S + Phi(next) - Phi(cur) <= 0, with
    score = 25*A - 6*S, give
    25 * sum A <= (28/5) * sum S + Phi(first) - Phi(last);
(2) finite ratio form A/S <= 28/125 plus the explicit
    Phi-range error (407/20) / (25 * sum S);
(3) Gamma arithmetic: (28/125) * (317/200) = 2219/6250,
    so 1 / (1 - 2219/6250) = 6250/4031 < 155049/100000,
    using log2(3) < 317/200 in explicit hypothesis form, and
    route (1/2)/(1+Gamma) >= 4031/20562 > 0.19604
    (not > 0.19605).
Named consumer: StepOnS / Q(B) survival tail; supersedes the
landed mu = 39/100 SplitMu390 (lean-a5da6ba004e3) and the
superseded mu395 delegate lean-ae3d4a5a5858.  No S cover,
StepOnS, Q(B) pointwise bound or persistence is asserted. -/

namespace SplitMu400

/-- Telescoping over a block sequence at mu = 2/5.  The
per-block inequality is the finite-check hypothesis, explicit. -/
theorem telescope {n : ℕ} {A S : ℕ → ℤ} {Phi : ℕ → ℚ}
    (hblock : ∀ i < n, (25 * A i - 6 * S i : ℚ) + 2 / 5 * S i
      + Phi (i + 1) - Phi i ≤ 0) :
    25 * ∑ i ∈ Finset.range n, (A i : ℚ)
      ≤ 28 / 5 * ∑ i ∈ Finset.range n, (S i : ℚ)
        + Phi 0 - Phi n := by
  have hsum : ∑ i ∈ Finset.range n,
        ((25 * A i - 6 * S i : ℚ) + 2 / 5 * S i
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
        ((25 * A i - 6 * S i : ℚ) + 2 / 5 * S i
          + Phi (i + 1) - Phi i)
      = 25 * ∑ i ∈ Finset.range n, (A i : ℚ)
        - 28 / 5 * ∑ i ∈ Finset.range n, (S i : ℚ)
        + (Phi n - Phi 0) := by
    calc ∑ i ∈ Finset.range n,
          ((25 * A i - 6 * S i : ℚ) + 2 / 5 * S i
            + Phi (i + 1) - Phi i)
        = ∑ i ∈ Finset.range n,
            (25 * (A i : ℚ) - 28 / 5 * (S i : ℚ)
              + (Phi (i + 1) - Phi i)) := by
          apply Finset.sum_congr rfl
          intro i _
          push_cast
          ring
      _ = 25 * ∑ i ∈ Finset.range n, (A i : ℚ)
            - 28 / 5 * ∑ i ∈ Finset.range n, (S i : ℚ)
            + (Phi n - Phi 0) := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
            ← Finset.mul_sum, ← Finset.mul_sum, htel]
  rw [hrewrite] at hsum
  linarith

/-- Finite ratio form: total A / total S <= 28/125 plus the
explicit Phi-range error.  The range bound `Phi u - Phi v <=
407/20` is the table range [-126500, 77000]/10000, as an
explicit hypothesis. -/
theorem ratio_le {n : ℕ} {A S : ℕ → ℤ} {Phi : ℕ → ℚ}
    (hblock : ∀ i < n, (25 * A i - 6 * S i : ℚ) + 2 / 5 * S i
      + Phi (i + 1) - Phi i ≤ 0)
    (hrange : ∀ u v : ℕ, Phi u - Phi v ≤ 407 / 20)
    (hSpos : 0 < ∑ i ∈ Finset.range n, (S i : ℚ)) :
    (∑ i ∈ Finset.range n, (A i : ℚ))
        / (∑ i ∈ Finset.range n, (S i : ℚ))
      ≤ 28 / 125
        + (407 / 20)
          / (25 * ∑ i ∈ Finset.range n, (S i : ℚ)) := by
  have ht := telescope hblock
  have hr := hrange 0 n
  rw [div_le_iff₀ hSpos]
  have heq : (28 / 125
        + (407 / 20)
          / (25 * ∑ i ∈ Finset.range n, (S i : ℚ)))
        * (∑ i ∈ Finset.range n, (S i : ℚ))
      = 28 / 125 * (∑ i ∈ Finset.range n, (S i : ℚ))
        + 407 / 500 := by
    have hT : (∑ i ∈ Finset.range n, (S i : ℚ)) ≠ 0 := ne_of_gt hSpos
    field_simp
    ring
  rw [heq]
  linarith [ht, hr]

/-- Gamma and route arithmetic: with A/S <= 28/125 and
log2(3) < 317/200 (explicit hypothesis form in the source),
Gamma = 1 / (1 - (A/S) * log2 3) <= 6250/4031 < 1.55049,
and route = (1/2) / (1 + Gamma) >= 4031/20562 > 0.19604
(not > 0.19605). -/
theorem gamma_route_arith :
    (28 / 125 : ℚ) * (317 / 200) = 2219 / 6250
      ∧ (1 : ℚ) / (1 - 2219 / 6250) = 6250 / 4031
      ∧ (6250 / 4031 : ℚ) < 155049 / 100000
      ∧ (1 / 2 : ℚ) / (1 + 6250 / 4031) = 4031 / 20562
      ∧ (19604 / 100000 : ℚ) < 4031 / 20562
      ∧ ¬ (19605 / 100000 : ℚ) < 4031 / 20562 := by
  norm_num

/-- mu = 2/5 improves the landed mu = 2/5 (SplitMu390),
and the finite-check margins of n-5137ebd65c (worst -0.10 on
listed starts, -0.09 on the subclass, analytic deep
diff <= -0.01) are strict.  The margins themselves are
hypotheses of the source finite check, not proved here. -/
theorem mu400_facts :
    (39 / 100 : ℚ) < 2 / 5
      ∧ (-10 / 100 : ℚ) < 0 ∧ (-9 / 100 : ℚ) < 0
      ∧ (-1 / 100 : ℚ) < 0 := by
  norm_num

end SplitMu400
