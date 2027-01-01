import Mathlib

/-! Split potential mu = 21/50, Gamma < 1.54745
(delegate lean-405e84a16600; source thinking-b n-a03cd186b3,
script audit/verify_thinking_b_mu420.py with
audit/thinking_b_mu420_phi10000.txt, exact scale 10000, paper +
finite check: 46032 Phi values, 142 distinct, range
[-126500, 77000]/10000; 371387440 listed candidates worst
-0.10; 150167860 subclass candidates worst -0.03).
Exact bounds: A/S <= 279/1250, Gamma <= 250000/161557 =
1.54744146... < 1.54745 (not < 1.54744), route =
161557/823114 = 0.19627536... > 0.19627 (not > 0.19628).

Abstract conditional formalization only.  The split-Phi table
(mod 2^26 classes), the V-layer classification and the finite
candidate checks are explicit hypotheses here, NOT proved;
Phi is an arbitrary rational-valued function on block states
satisfying the stated range bound.  What is proved:
(1) telescoping: blocks each satisfying
    score + (21/50)*S + Phi(next) - Phi(cur) <= 0, with
    score = 25*A - 6*S, give
    25 * sum A <= (279/50) * sum S + Phi(first) - Phi(last);
(2) finite ratio form A/S <= 279/1250 plus the explicit
    Phi-range error (407/20) / (25 * sum S);
(3) Gamma arithmetic: (279/1250) * (317/200) = 88443/250000,
    so 1 / (1 - 88443/250000) = 250000/161557 < 154745/100000
    (not < 154744/100000), using log2(3) < 317/200 in explicit
    hypothesis form, and route (1/2)/(1+Gamma) >=
    161557/823114 > 0.19627 (not > 0.19628).
Named consumer: StepOnS / Q(B) survival tail; supersedes the
mu = 83/200 delegate lean-7496262624ac and landed SplitMu415.
No S cover, StepOnS, Q(B) pointwise bound or persistence is
asserted.  PREP draft by lean-c 2026-12-17, do-not-submit
until 405e is taken properly by a free Lean lane. -/

namespace SplitMu420

/-- Telescoping over a block sequence at mu = 21/50.  The
per-block inequality is the finite-check hypothesis, explicit. -/
theorem telescope {n : ℕ} {A S : ℕ → ℤ} {Phi : ℕ → ℚ}
    (hblock : ∀ i < n, (25 * A i - 6 * S i : ℚ) + 21 / 50 * S i
      + Phi (i + 1) - Phi i ≤ 0) :
    25 * ∑ i ∈ Finset.range n, (A i : ℚ)
      ≤ 279 / 50 * ∑ i ∈ Finset.range n, (S i : ℚ)
        + Phi 0 - Phi n := by
  have hsum : ∑ i ∈ Finset.range n,
        ((25 * A i - 6 * S i : ℚ) + 21 / 50 * S i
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
        ((25 * A i - 6 * S i : ℚ) + 21 / 50 * S i
          + Phi (i + 1) - Phi i)
      = 25 * ∑ i ∈ Finset.range n, (A i : ℚ)
        - 279 / 50 * ∑ i ∈ Finset.range n, (S i : ℚ)
        + (Phi n - Phi 0) := by
    calc ∑ i ∈ Finset.range n,
          ((25 * A i - 6 * S i : ℚ) + 21 / 50 * S i
            + Phi (i + 1) - Phi i)
        = ∑ i ∈ Finset.range n,
            (25 * (A i : ℚ) - 279 / 50 * (S i : ℚ)
              + (Phi (i + 1) - Phi i)) := by
          apply Finset.sum_congr rfl
          intro i _
          push_cast
          ring
      _ = 25 * ∑ i ∈ Finset.range n, (A i : ℚ)
            - 279 / 50 * ∑ i ∈ Finset.range n, (S i : ℚ)
            + (Phi n - Phi 0) := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
            ← Finset.mul_sum, ← Finset.mul_sum, htel]
  rw [hrewrite] at hsum
  linarith

/-- Finite ratio form: total A / total S <= 279/1250 plus the
explicit Phi-range error.  The range bound `Phi u - Phi v <=
407/20` is the table range [-126500, 77000]/10000, as an
explicit hypothesis. -/
theorem ratio_le {n : ℕ} {A S : ℕ → ℤ} {Phi : ℕ → ℚ}
    (hblock : ∀ i < n, (25 * A i - 6 * S i : ℚ) + 21 / 50 * S i
      + Phi (i + 1) - Phi i ≤ 0)
    (hrange : ∀ u v : ℕ, Phi u - Phi v ≤ 407 / 20)
    (hSpos : 0 < ∑ i ∈ Finset.range n, (S i : ℚ)) :
    (∑ i ∈ Finset.range n, (A i : ℚ))
        / (∑ i ∈ Finset.range n, (S i : ℚ))
      ≤ 279 / 1250
        + (407 / 20)
          / (25 * ∑ i ∈ Finset.range n, (S i : ℚ)) := by
  have ht := telescope hblock
  have hr := hrange 0 n
  rw [div_le_iff₀ hSpos]
  have heq : (279 / 1250
        + (407 / 20)
          / (25 * ∑ i ∈ Finset.range n, (S i : ℚ)))
        * (∑ i ∈ Finset.range n, (S i : ℚ))
      = 279 / 1250 * (∑ i ∈ Finset.range n, (S i : ℚ))
        + 407 / 500 := by
    have hT : (∑ i ∈ Finset.range n, (S i : ℚ)) ≠ 0 := ne_of_gt hSpos
    field_simp
    ring
  rw [heq]
  linarith [ht, hr]

/-- Gamma and route arithmetic: with A/S <= 279/1250 and
log2(3) < 317/200 (explicit hypothesis form in the source),
Gamma = 1 / (1 - (A/S) * log2 3) <= 250000/161557 < 1.54745
(NOT < 1.54744), and route = (1/2) / (1 + Gamma) >=
161557/823114 > 0.19627 (not > 0.19628). -/
theorem gamma_route_arith :
    (279 / 1250 : ℚ) * (317 / 200) = 88443 / 250000
      ∧ (1 : ℚ) / (1 - 88443 / 250000) = 250000 / 161557
      ∧ (250000 / 161557 : ℚ) < 154745 / 100000
      ∧ (1 / 2 : ℚ) / (1 + 250000 / 161557) = 161557 / 823114
      ∧ ¬ (250000 / 161557 : ℚ) < 154744 / 100000
      ∧ (19627 / 100000 : ℚ) < 161557 / 823114
      ∧ ¬ (19628 / 100000 : ℚ) < 161557 / 823114 := by
  norm_num

/-- mu = 21/50 improves mu = 83/200 (mu415), and the finite-check
margins of n-a03cd186b3 (worst -0.10 on listed candidates,
-0.03 on the subclass) are strict.  The margins themselves
are hypotheses of the source finite check, not proved here. -/
theorem mu420_facts :
    (83 / 200 : ℚ) < 21 / 50
      ∧ (-10 / 100 : ℚ) < 0 ∧ (-3 / 100 : ℚ) < 0 := by
  norm_num

#print axioms telescope
#print axioms ratio_le
#print axioms gamma_route_arith
#print axioms mu420_facts

end SplitMu420
