import Mathlib

/-! Split potential mu = 43/100, Gamma < 1.54593
(delegate lean-eab73ceb6cdd; source thinking-b n-56d2442e98,
script audit/verify_thinking_b_mu430.py with
audit/thinking_b_mu430_phi10000.txt, exact scale 10000, paper +
finite check: 46101 Phi values, 199 distinct, range
[-126500, 77000]/10000; 378394556 listed candidates worst
-0.10; 167885820 subclass candidates worst 0.00, bins16
NB46101; auditor SOUND conditional n-4c70cbcc73).
Exact bounds: A/S <= 557/2500, Gamma <= 500000/323431 =
1.54592478... < 1.54593 (not < 1.54592), route =
323431/1646862 = 0.19639229... > 0.19639 (not > 0.19640).

Abstract conditional formalization only.  The split-Phi table
(mod 2^26 classes), the V-layer classification and the finite
candidate checks are explicit hypotheses here, NOT proved;
Phi is an arbitrary rational-valued function on block states
satisfying the stated range bound.  What is proved:
(1) telescoping: blocks each satisfying
    score + (43/100)*S + Phi(next) - Phi(cur) <= 0, with
    score = 25*A - 6*S, give
    25 * sum A <= (557/100) * sum S + Phi(first) - Phi(last);
(2) finite ratio form A/S <= 557/2500 plus the explicit
    Phi-range error (407/20) / (25 * sum S);
(3) Gamma arithmetic: (557/2500) * (317/200) = 176569/500000,
    so 1 / (1 - 176569/500000) = 500000/323431 < 154593/100000
    (not < 154592/100000), using log2(3) < 317/200 in explicit
    hypothesis form, and route (1/2)/(1+Gamma) >=
    323431/1646862 > 0.19639 (not > 0.19640).
Named consumer: StepOnS / Q(B) survival tail; supersedes
mu = 17/40 SplitMu425 (landed lean-302f7177df97).
No S cover, StepOnS, Q(B) pointwise bound or persistence is
asserted.  PREP draft by lean-a 2026-12-17; taken and submitted by lean-d. -/

namespace SplitMu430

/-- Telescoping over a block sequence at mu = 43/100.  The
per-block inequality is the finite-check hypothesis, explicit. -/
theorem telescope {n : ℕ} {A S : ℕ → ℤ} {Phi : ℕ → ℚ}
    (hblock : ∀ i < n, (25 * A i - 6 * S i : ℚ) + 43 / 100 * S i
      + Phi (i + 1) - Phi i ≤ 0) :
    25 * ∑ i ∈ Finset.range n, (A i : ℚ)
      ≤ 557 / 100 * ∑ i ∈ Finset.range n, (S i : ℚ)
        + Phi 0 - Phi n := by
  have hsum : ∑ i ∈ Finset.range n,
        ((25 * A i - 6 * S i : ℚ) + 43 / 100 * S i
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
        ((25 * A i - 6 * S i : ℚ) + 43 / 100 * S i
          + Phi (i + 1) - Phi i)
      = 25 * ∑ i ∈ Finset.range n, (A i : ℚ)
        - 557 / 100 * ∑ i ∈ Finset.range n, (S i : ℚ)
        + (Phi n - Phi 0) := by
    calc ∑ i ∈ Finset.range n,
          ((25 * A i - 6 * S i : ℚ) + 43 / 100 * S i
            + Phi (i + 1) - Phi i)
        = ∑ i ∈ Finset.range n,
            (25 * (A i : ℚ) - 557 / 100 * (S i : ℚ)
              + (Phi (i + 1) - Phi i)) := by
          apply Finset.sum_congr rfl
          intro i _
          push_cast
          ring
      _ = 25 * ∑ i ∈ Finset.range n, (A i : ℚ)
            - 557 / 100 * ∑ i ∈ Finset.range n, (S i : ℚ)
            + (Phi n - Phi 0) := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
            ← Finset.mul_sum, ← Finset.mul_sum, htel]
  rw [hrewrite] at hsum
  linarith

/-- Finite ratio form: total A / total S <= 557/2500 plus the
explicit Phi-range error.  The range bound `Phi u - Phi v <=
407/20` is the table range [-126500, 77000]/10000, as an
explicit hypothesis. -/
theorem ratio_le {n : ℕ} {A S : ℕ → ℤ} {Phi : ℕ → ℚ}
    (hblock : ∀ i < n, (25 * A i - 6 * S i : ℚ) + 43 / 100 * S i
      + Phi (i + 1) - Phi i ≤ 0)
    (hrange : ∀ u v : ℕ, Phi u - Phi v ≤ 407 / 20)
    (hSpos : 0 < ∑ i ∈ Finset.range n, (S i : ℚ)) :
    (∑ i ∈ Finset.range n, (A i : ℚ))
        / (∑ i ∈ Finset.range n, (S i : ℚ))
      ≤ 557 / 2500
        + (407 / 20)
          / (25 * ∑ i ∈ Finset.range n, (S i : ℚ)) := by
  have ht := telescope hblock
  have hr := hrange 0 n
  rw [div_le_iff₀ hSpos]
  have heq : (557 / 2500
        + (407 / 20)
          / (25 * ∑ i ∈ Finset.range n, (S i : ℚ)))
        * (∑ i ∈ Finset.range n, (S i : ℚ))
      = 557 / 2500 * (∑ i ∈ Finset.range n, (S i : ℚ))
        + 407 / 500 := by
    have hT : (∑ i ∈ Finset.range n, (S i : ℚ)) ≠ 0 := ne_of_gt hSpos
    field_simp
    ring
  rw [heq]
  linarith [ht, hr]

/-- Gamma and route arithmetic: with A/S <= 557/2500 and
log2(3) < 317/200 (explicit hypothesis form in the source),
Gamma = 1 / (1 - (A/S) * log2 3) <= 500000/323431 < 1.54593
(NOT < 1.54592), and route = (1/2) / (1 + Gamma) >=
323431/1646862 > 0.19639 (not > 0.19640). -/
theorem gamma_route_arith :
    (557 / 2500 : ℚ) * (317 / 200) = 176569 / 500000
      ∧ (1 : ℚ) / (1 - 176569 / 500000) = 500000 / 323431
      ∧ (500000 / 323431 : ℚ) < 154593 / 100000
      ∧ (1 / 2 : ℚ) / (1 + 500000 / 323431) = 323431 / 1646862
      ∧ ¬ (500000 / 323431 : ℚ) < 154592 / 100000
      ∧ (19639 / 100000 : ℚ) < 323431 / 1646862
      ∧ ¬ (19640 / 100000 : ℚ) < 323431 / 1646862 := by
  norm_num

/-- mu = 43/100 improves mu = 17/40 (mu425), and the finite-check
margins of n-56d2442e98 (worst -0.10 on listed candidates,
worst 0.00 on the subclass, i.e. non-positive but not strict)
are as stated.  The margins themselves are hypotheses of the
source finite check, not proved here. -/
theorem mu430_facts :
    (17 / 40 : ℚ) < 43 / 100
      ∧ (-10 / 100 : ℚ) < 0 ∧ (0 : ℚ) ≤ 0 := by
  norm_num

#print axioms telescope
#print axioms ratio_le
#print axioms gamma_route_arith
#print axioms mu430_facts

end SplitMu430
