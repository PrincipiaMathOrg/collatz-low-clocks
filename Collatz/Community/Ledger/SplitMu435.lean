import Mathlib

/-! Split potential mu = 87/200, Gamma < 1.54517
(delegate lean-765743f6858e; source thinking-b n-14167a5148,
script audit/verify_thinking_b_mu435.py with
audit/thinking_b_mu435_phi10000.txt, exact scale 10000, paper +
finite check: 46148 Phi values, 245 distinct, range
[-126500, 77000]/10000; final listed 371889392 candidates
0 blockers worst <= 0.00, subclass 175775940 candidates
0 blockers worst <= 0.00, bins19 NB46148; auditor SOUND
conditional n-ff7fc38c08).
Exact bounds: A/S <= 1113/5000, Gamma <= 1000000/647179 =
1.54516756... < 1.54517 (not < 1.54516), route =
647179/3294358 = 0.19645071... > 0.19645 (not > 0.19646).

Abstract conditional formalization only.  The split-Phi table
(mod 2^26 classes), the V-layer classification and the finite
candidate checks are explicit hypotheses here, NOT proved;
Phi is an arbitrary rational-valued function on block states
satisfying the stated range bound.  What is proved:
(1) telescoping: blocks each satisfying
    score + (87/200)*S + Phi(next) - Phi(cur) <= 0, with
    score = 25*A - 6*S, give
    25 * sum A <= (1113/200) * sum S + Phi(first) - Phi(last);
(2) finite ratio form A/S <= 1113/5000 plus the explicit
    Phi-range error (407/20) / (25 * sum S);
(3) Gamma arithmetic: (1113/5000) * (317/200) = 352821/1000000,
    so 1 / (1 - 352821/1000000) = 1000000/647179 < 154517/100000
    (not < 154516/100000), using log2(3) < 317/200 in explicit
    hypothesis form, and route (1/2)/(1+Gamma) >=
    647179/3294358 > 0.19645 (not > 0.19646).
Named consumer: StepOnS / Q(B) survival tail; supersedes
mu = 43/100 SplitMu430 (landed lean-eab73ceb6cdd b303d7c4).
No S cover, StepOnS, Q(B) pointwise bound or persistence is
asserted.  PREP draft by lean-a 2026-12-17 while holding
lean-a7f73cb203c8 shard chain; do-not-submit until 7657 is
taken properly by a free Lean lane. -/

namespace SplitMu435

/-- Telescoping over a block sequence at mu = 87/200.  The
per-block inequality is the finite-check hypothesis, explicit. -/
theorem telescope {n : ℕ} {A S : ℕ → ℤ} {Phi : ℕ → ℚ}
    (hblock : ∀ i < n, (25 * A i - 6 * S i : ℚ) + 87 / 200 * S i
      + Phi (i + 1) - Phi i ≤ 0) :
    25 * ∑ i ∈ Finset.range n, (A i : ℚ)
      ≤ 1113 / 200 * ∑ i ∈ Finset.range n, (S i : ℚ)
        + Phi 0 - Phi n := by
  have hsum : ∑ i ∈ Finset.range n,
        ((25 * A i - 6 * S i : ℚ) + 87 / 200 * S i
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
        ((25 * A i - 6 * S i : ℚ) + 87 / 200 * S i
          + Phi (i + 1) - Phi i)
      = 25 * ∑ i ∈ Finset.range n, (A i : ℚ)
        - 1113 / 200 * ∑ i ∈ Finset.range n, (S i : ℚ)
        + (Phi n - Phi 0) := by
    calc ∑ i ∈ Finset.range n,
          ((25 * A i - 6 * S i : ℚ) + 87 / 200 * S i
            + Phi (i + 1) - Phi i)
        = ∑ i ∈ Finset.range n,
            (25 * (A i : ℚ) - 1113 / 200 * (S i : ℚ)
              + (Phi (i + 1) - Phi i)) := by
          apply Finset.sum_congr rfl
          intro i _
          push_cast
          ring
      _ = 25 * ∑ i ∈ Finset.range n, (A i : ℚ)
            - 1113 / 200 * ∑ i ∈ Finset.range n, (S i : ℚ)
            + (Phi n - Phi 0) := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
            ← Finset.mul_sum, ← Finset.mul_sum, htel]
  rw [hrewrite] at hsum
  linarith

/-- Finite ratio form: total A / total S <= 1113/5000 plus the
explicit Phi-range error.  The range bound `Phi u - Phi v <=
407/20` is the table range [-126500, 77000]/10000, as an
explicit hypothesis. -/
theorem ratio_le {n : ℕ} {A S : ℕ → ℤ} {Phi : ℕ → ℚ}
    (hblock : ∀ i < n, (25 * A i - 6 * S i : ℚ) + 87 / 200 * S i
      + Phi (i + 1) - Phi i ≤ 0)
    (hrange : ∀ u v : ℕ, Phi u - Phi v ≤ 407 / 20)
    (hSpos : 0 < ∑ i ∈ Finset.range n, (S i : ℚ)) :
    (∑ i ∈ Finset.range n, (A i : ℚ))
        / (∑ i ∈ Finset.range n, (S i : ℚ))
      ≤ 1113 / 5000
        + (407 / 20)
          / (25 * ∑ i ∈ Finset.range n, (S i : ℚ)) := by
  have ht := telescope hblock
  have hr := hrange 0 n
  rw [div_le_iff₀ hSpos]
  have heq : (1113 / 5000
        + (407 / 20)
          / (25 * ∑ i ∈ Finset.range n, (S i : ℚ)))
        * (∑ i ∈ Finset.range n, (S i : ℚ))
      = 1113 / 5000 * (∑ i ∈ Finset.range n, (S i : ℚ))
        + 407 / 500 := by
    have hT : (∑ i ∈ Finset.range n, (S i : ℚ)) ≠ 0 := ne_of_gt hSpos
    field_simp
    ring
  rw [heq]
  linarith [ht, hr]

/-- Gamma and route arithmetic: with A/S <= 1113/5000 and
log2(3) < 317/200 (explicit hypothesis form in the source),
Gamma = 1 / (1 - (A/S) * log2 3) <= 1000000/647179 < 1.54517
(NOT < 1.54516), and route = (1/2) / (1 + Gamma) >=
647179/3294358 > 0.19645 (not > 0.19646). -/
theorem gamma_route_arith :
    (1113 / 5000 : ℚ) * (317 / 200) = 352821 / 1000000
      ∧ (1 : ℚ) / (1 - 352821 / 1000000) = 1000000 / 647179
      ∧ (1000000 / 647179 : ℚ) < 154517 / 100000
      ∧ (1 / 2 : ℚ) / (1 + 1000000 / 647179) = 647179 / 3294358
      ∧ ¬ (1000000 / 647179 : ℚ) < 154516 / 100000
      ∧ (19645 / 100000 : ℚ) < 647179 / 3294358
      ∧ ¬ (19646 / 100000 : ℚ) < 647179 / 3294358 := by
  norm_num

/-- mu = 87/200 improves mu = 43/100 (mu430), and the finite-check
outcome of n-14167a5148 (0 blockers on 371889392 listed and
175775940 subclass candidates, worst <= 0.00) is non-positive.
The finite check itself is a hypothesis of the source, not
proved here. -/
theorem mu435_facts :
    (43 / 100 : ℚ) < 87 / 200
      ∧ (0 : ℚ) ≤ 0 := by
  norm_num

#print axioms telescope
#print axioms ratio_le
#print axioms gamma_route_arith
#print axioms mu435_facts

end SplitMu435
