import Mathlib

/-! Split potential mu = 39/100, Gamma < 1.55201
(delegate lean-a5da6ba004e3; source thinking-b n-8cae363535,
script audit/verify_thinking_b_mu390.py with
audit/thinking_b_mu390_phi10000.txt, exact scale 10000, paper +
finite check: 45957 Phi values, 54 distinct, range
[-126500, 77000]/10000; V >= -13 starts 108964492 candidates,
0 blockers, worst -0.10; deep10 subclass starts 323646,
89069764 candidates, worst -0.37; analytic deep diff <= -0.01).

Abstract conditional formalization only.  The split-Phi table
(mod 2^26 classes), the V-layer classification and the finite
candidate checks are explicit hypotheses here, NOT proved; Phi
is an arbitrary rational-valued function on block states
satisfying the stated range bound.  What is proved:
(1) telescoping: blocks each satisfying
    score + (39/100)*S + Phi(next) - Phi(cur) <= 0, with
    score = 25*A - 6*S, give
    25 * sum A <= (561/100) * sum S + Phi(first) - Phi(last);
(2) finite ratio form A/S <= 561/2500 plus the explicit
    Phi-range error (407/20) / (25 * sum S);
(3) Gamma arithmetic: (561/2500) * (317/200) = 177837/500000,
    so 1 / (1 - 177837/500000) = 500000/322163 < 155201/100000,
    using log2(3) < 317/200 in explicit hypothesis form, and
    route (1/2)/(1+Gamma) >= 322163/1644326 > 0.19592
    (not > 0.19593).
Named consumer: StepOnS / Q(B) survival tail; supersedes the
landed mu = 387/1000 SplitMu387 (lean-21b6ce0a6f9d).  No
S cover, StepOnS, Q(B) pointwise bound or persistence is
asserted. -/

namespace SplitMu390

/-- Telescoping over a block sequence at mu = 39/100.  The
per-block inequality is the finite-check hypothesis, explicit. -/
theorem telescope {n : ℕ} {A S : ℕ → ℤ} {Phi : ℕ → ℚ}
    (hblock : ∀ i < n, (25 * A i - 6 * S i : ℚ) + 39 / 100 * S i
      + Phi (i + 1) - Phi i ≤ 0) :
    25 * ∑ i ∈ Finset.range n, (A i : ℚ)
      ≤ 561 / 100 * ∑ i ∈ Finset.range n, (S i : ℚ)
        + Phi 0 - Phi n := by
  have hsum : ∑ i ∈ Finset.range n,
        ((25 * A i - 6 * S i : ℚ) + 39 / 100 * S i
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
        ((25 * A i - 6 * S i : ℚ) + 39 / 100 * S i
          + Phi (i + 1) - Phi i)
      = 25 * ∑ i ∈ Finset.range n, (A i : ℚ)
        - 561 / 100 * ∑ i ∈ Finset.range n, (S i : ℚ)
        + (Phi n - Phi 0) := by
    calc ∑ i ∈ Finset.range n,
          ((25 * A i - 6 * S i : ℚ) + 39 / 100 * S i
            + Phi (i + 1) - Phi i)
        = ∑ i ∈ Finset.range n,
            (25 * (A i : ℚ) - 561 / 100 * (S i : ℚ)
              + (Phi (i + 1) - Phi i)) := by
          apply Finset.sum_congr rfl
          intro i _
          push_cast
          ring
      _ = 25 * ∑ i ∈ Finset.range n, (A i : ℚ)
            - 561 / 100 * ∑ i ∈ Finset.range n, (S i : ℚ)
            + (Phi n - Phi 0) := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
            ← Finset.mul_sum, ← Finset.mul_sum, htel]
  rw [hrewrite] at hsum
  linarith

/-- Finite ratio form: total A / total S <= 561/2500 plus the
explicit Phi-range error.  The range bound `Phi u - Phi v <=
2041/100` is the table range [-126500, 77000]/10000, as an
explicit hypothesis. -/
theorem ratio_le {n : ℕ} {A S : ℕ → ℤ} {Phi : ℕ → ℚ}
    (hblock : ∀ i < n, (25 * A i - 6 * S i : ℚ) + 39 / 100 * S i
      + Phi (i + 1) - Phi i ≤ 0)
    (hrange : ∀ u v : ℕ, Phi u - Phi v ≤ 407 / 20)
    (hSpos : 0 < ∑ i ∈ Finset.range n, (S i : ℚ)) :
    (∑ i ∈ Finset.range n, (A i : ℚ))
        / (∑ i ∈ Finset.range n, (S i : ℚ))
      ≤ 561 / 2500
        + (407 / 20)
          / (25 * ∑ i ∈ Finset.range n, (S i : ℚ)) := by
  have ht := telescope hblock
  have hr := hrange 0 n
  rw [div_le_iff₀ hSpos]
  have heq : (561 / 2500
        + (407 / 20)
          / (25 * ∑ i ∈ Finset.range n, (S i : ℚ)))
        * (∑ i ∈ Finset.range n, (S i : ℚ))
      = 561 / 2500 * (∑ i ∈ Finset.range n, (S i : ℚ))
        + 407 / 500 := by
    have hT : (∑ i ∈ Finset.range n, (S i : ℚ)) ≠ 0 := ne_of_gt hSpos
    field_simp
    ring
  rw [heq]
  linarith [ht, hr]

/-- Gamma and route arithmetic: with A/S <= 561/2500 and
log2(3) < 317/200 (explicit hypothesis form in the source),
Gamma = 1 / (1 - (A/S) * log2 3) <= 500000/322163 < 1.55201,
and route = (1/2) / (1 + Gamma) >= 322163/1644326 > 0.19592
(not > 0.19593). -/
theorem gamma_route_arith :
    (561 / 2500 : ℚ) * (317 / 200) = 177837 / 500000
      ∧ (1 : ℚ) / (1 - 177837 / 500000) = 500000 / 322163
      ∧ (500000 / 322163 : ℚ) < 155201 / 100000
      ∧ (1 / 2 : ℚ) / (1 + 500000 / 322163) = 322163 / 1644326
      ∧ (19592 / 100000 : ℚ) < 322163 / 1644326
      ∧ ¬ (19593 / 100000 : ℚ) < 322163 / 1644326 := by
  norm_num

/-- mu = 39/100 improves the landed mu = 387/1000
(SplitMu387), and the finite-check margins of n-8cae363535
(worst -0.10 on listed starts, -0.37 on the deep10 subclass,
analytic deep diff <= -0.01) are strict.  The margins themselves
are hypotheses of the source finite check, not proved here. -/
theorem mu390_facts :
    (387 / 1000 : ℚ) < 39 / 100
      ∧ (-10 / 100 : ℚ) < 0 ∧ (-37 / 100 : ℚ) < 0
      ∧ (-1 / 100 : ℚ) < 0 := by
  norm_num

end SplitMu390
