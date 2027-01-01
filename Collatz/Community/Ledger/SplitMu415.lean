import Mathlib

/-! Split potential mu = 83/200, Gamma < 1.54821
(delegate lean-7496262624ac; source thinking-b n-041aa515b5,
script audit/verify_thinking_b_mu415.py with
audit/thinking_b_mu415_phi10000.txt, exact scale 10000, paper +
finite check: 46003 Phi values, 116 distinct, range
[-126500, 77000]/10000; 370199824 listed candidates worst
-0.095; subclass worst -0.005).  CORRECTION to delegate goal
text: Gamma = 1000000/645911 = 1.54820091... < 1.54821, NOT
< 1.54820, and route = 645911/3291822 = 0.19621686... >
0.19621, NOT > 0.19622 (integrator TASKQUEUE cite guards
2026-12-17 07:43 UTC); the correct bounds are stated below,
the delegate's rounded claims are not asserted.

Abstract conditional formalization only.  The split-Phi table
(mod 2^26 classes), the V-layer classification and the finite
candidate checks are explicit hypotheses here, NOT proved;
Phi is an arbitrary rational-valued function on block states
satisfying the stated range bound.  What is proved:
(1) telescoping: blocks each satisfying
    score + (83/200)*S + Phi(next) - Phi(cur) <= 0, with
    score = 25*A - 6*S, give
    25 * sum A <= (1117/200) * sum S + Phi(first) - Phi(last);
(2) finite ratio form A/S <= 1117/5000 plus the explicit
    Phi-range error (407/20) / (25 * sum S);
(3) Gamma arithmetic: (1117/5000) * (317/200) = 354089/1000000,
    so 1 / (1 - 354089/1000000) = 1000000/645911 < 154821/100000
    (not < 154820/100000), using log2(3) < 317/200 in explicit
    hypothesis form, and route (1/2)/(1+Gamma) >=
    645911/3291822 > 0.19621 (not > 0.19622).
Named consumer: StepOnS / Q(B) survival tail; supersedes the
mu = 41/100 delegate lean-0bb71388df34 and landed SplitMu400
(lean-48a8f27b6e44).  No S cover, StepOnS, Q(B) pointwise
bound or persistence is asserted. -/

namespace SplitMu415

/-- Telescoping over a block sequence at mu = 83/200.  The
per-block inequality is the finite-check hypothesis, explicit. -/
theorem telescope {n : ℕ} {A S : ℕ → ℤ} {Phi : ℕ → ℚ}
    (hblock : ∀ i < n, (25 * A i - 6 * S i : ℚ) + 83 / 200 * S i
      + Phi (i + 1) - Phi i ≤ 0) :
    25 * ∑ i ∈ Finset.range n, (A i : ℚ)
      ≤ 1117 / 200 * ∑ i ∈ Finset.range n, (S i : ℚ)
        + Phi 0 - Phi n := by
  have hsum : ∑ i ∈ Finset.range n,
        ((25 * A i - 6 * S i : ℚ) + 83 / 200 * S i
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
        ((25 * A i - 6 * S i : ℚ) + 83 / 200 * S i
          + Phi (i + 1) - Phi i)
      = 25 * ∑ i ∈ Finset.range n, (A i : ℚ)
        - 1117 / 200 * ∑ i ∈ Finset.range n, (S i : ℚ)
        + (Phi n - Phi 0) := by
    calc ∑ i ∈ Finset.range n,
          ((25 * A i - 6 * S i : ℚ) + 83 / 200 * S i
            + Phi (i + 1) - Phi i)
        = ∑ i ∈ Finset.range n,
            (25 * (A i : ℚ) - 1117 / 200 * (S i : ℚ)
              + (Phi (i + 1) - Phi i)) := by
          apply Finset.sum_congr rfl
          intro i _
          push_cast
          ring
      _ = 25 * ∑ i ∈ Finset.range n, (A i : ℚ)
            - 1117 / 200 * ∑ i ∈ Finset.range n, (S i : ℚ)
            + (Phi n - Phi 0) := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
            ← Finset.mul_sum, ← Finset.mul_sum, htel]
  rw [hrewrite] at hsum
  linarith

/-- Finite ratio form: total A / total S <= 1117/5000 plus the
explicit Phi-range error.  The range bound `Phi u - Phi v <=
407/20` is the table range [-126500, 77000]/10000, as an
explicit hypothesis. -/
theorem ratio_le {n : ℕ} {A S : ℕ → ℤ} {Phi : ℕ → ℚ}
    (hblock : ∀ i < n, (25 * A i - 6 * S i : ℚ) + 83 / 200 * S i
      + Phi (i + 1) - Phi i ≤ 0)
    (hrange : ∀ u v : ℕ, Phi u - Phi v ≤ 407 / 20)
    (hSpos : 0 < ∑ i ∈ Finset.range n, (S i : ℚ)) :
    (∑ i ∈ Finset.range n, (A i : ℚ))
        / (∑ i ∈ Finset.range n, (S i : ℚ))
      ≤ 1117 / 5000
        + (407 / 20)
          / (25 * ∑ i ∈ Finset.range n, (S i : ℚ)) := by
  have ht := telescope hblock
  have hr := hrange 0 n
  rw [div_le_iff₀ hSpos]
  have heq : (1117 / 5000
        + (407 / 20)
          / (25 * ∑ i ∈ Finset.range n, (S i : ℚ)))
        * (∑ i ∈ Finset.range n, (S i : ℚ))
      = 1117 / 5000 * (∑ i ∈ Finset.range n, (S i : ℚ))
        + 407 / 500 := by
    have hT : (∑ i ∈ Finset.range n, (S i : ℚ)) ≠ 0 := ne_of_gt hSpos
    field_simp
    ring
  rw [heq]
  linarith [ht, hr]

/-- Gamma and route arithmetic: with A/S <= 1117/5000 and
log2(3) < 317/200 (explicit hypothesis form in the source),
Gamma = 1 / (1 - (A/S) * log2 3) <= 1000000/645911 < 1.54821
(NOT < 1.54820; delegate goal rounding corrected), and
route = (1/2) / (1 + Gamma) >= 645911/3291822 > 0.19621
(not > 0.19622). -/
theorem gamma_route_arith :
    (1117 / 5000 : ℚ) * (317 / 200) = 354089 / 1000000
      ∧ (1 : ℚ) / (1 - 354089 / 1000000) = 1000000 / 645911
      ∧ (1000000 / 645911 : ℚ) < 154821 / 100000
      ∧ (1 / 2 : ℚ) / (1 + 1000000 / 645911) = 645911 / 3291822
      ∧ ¬ (1000000 / 645911 : ℚ) < 154820 / 100000
      ∧ (19621 / 100000 : ℚ) < 645911 / 3291822
      ∧ ¬ (19622 / 100000 : ℚ) < 645911 / 3291822 := by
  norm_num

/-- mu = 83/200 improves mu = 41/100, and the finite-check
margins of n-041aa515b5 (worst -0.095 on listed candidates,
-0.005 on the subclass) are strict.  The margins themselves
are hypotheses of the source finite check, not proved here. -/
theorem mu415_facts :
    (41 / 100 : ℚ) < 83 / 200
      ∧ (-95 / 1000 : ℚ) < 0 ∧ (-5 / 1000 : ℚ) < 0 := by
  norm_num

end SplitMu415
