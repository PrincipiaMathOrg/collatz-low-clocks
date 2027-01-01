import Mathlib

/-! Split potential mu = 9/20, Gamma < 1.54291
(delegate lean-b8381f31c016; source thinking-b n-b6ca5bb08f:
Phi audit/thinking_b_mu450_phi10000.txt, 46295 values x10000,
maxphi 7.74, min -19.75, bins NB46295, deep staircase codes
46293/46294; listed 45940 starts cand 0 blockers, subclass
396619 starts cand 0 blockers, deep analytic diffs <= -0.01).
Exact bounds: A/S <= 111/500, Gamma <= 100000/64813 =
1.54290034... < 1.54291 (not < 1.54290), route =
64813/329626 = 0.19662587... > 0.19662 (not > 0.19663).

Abstract conditional formalization only, in style of landed
SplitMu445.  The split-Phi table, V-layer classification and
finite candidate checks are explicit hypotheses here, NOT
proved; Phi is an arbitrary rational-valued function on block
states satisfying the stated range bound.  What is proved:
(1) telescoping: blocks each satisfying
    score + (9/20)*S + Phi(next) - Phi(cur) <= 0, with
    score = 25*A - 6*S, give
    25 * sum A <= (111/20) * sum S + Phi(first) - Phi(last);
(2) finite ratio form A/S <= 111/500 plus explicit Phi-range
    error (2749/100) / (25 * sum S), range [7.74-(-19.75)];
(3) Gamma arithmetic: (111/500) * (317/200) = 35187/100000,
    so 1 / (1 - 35187/100000) = 100000/64813 < 154291/100000
    (not < 154290/100000), using log2(3) < 317/200 in explicit
    hypothesis form, and route (1/2)/(1+Gamma) >=
    64813/329626 > 0.19662 (not > 0.19663).
Named consumer: StepOnS / Q(B) survival tail; supersedes
mu = 89/200 SplitMu445 (landed abstract-conditional).
No S cover, StepOnS, Q(B) pointwise bound or persistence is
asserted.  Draft lean-h 2026-12-17, constants exact-checked. -/

namespace SplitMu450

/-- Telescoping over a block sequence at mu = 9/20.  The
per-block inequality is the finite-check hypothesis, explicit. -/
theorem telescope {n : ℕ} {A S : ℕ → ℤ} {Phi : ℕ → ℚ}
    (hblock : ∀ i < n, (25 * A i - 6 * S i : ℚ) + 9 / 20 * S i
      + Phi (i + 1) - Phi i ≤ 0) :
    25 * ∑ i ∈ Finset.range n, (A i : ℚ)
      ≤ 111 / 20 * ∑ i ∈ Finset.range n, (S i : ℚ)
        + Phi 0 - Phi n := by
  have hsum : ∑ i ∈ Finset.range n,
        ((25 * A i - 6 * S i : ℚ) + 9 / 20 * S i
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
        ((25 * A i - 6 * S i : ℚ) + 9 / 20 * S i
          + Phi (i + 1) - Phi i)
      = 25 * ∑ i ∈ Finset.range n, (A i : ℚ)
        - 111 / 20 * ∑ i ∈ Finset.range n, (S i : ℚ)
        + (Phi n - Phi 0) := by
    calc ∑ i ∈ Finset.range n,
          ((25 * A i - 6 * S i : ℚ) + 9 / 20 * S i
            + Phi (i + 1) - Phi i)
        = ∑ i ∈ Finset.range n,
            (25 * (A i : ℚ) - 111 / 20 * (S i : ℚ)
              + (Phi (i + 1) - Phi i)) := by
          apply Finset.sum_congr rfl
          intro i _
          push_cast
          ring
      _ = 25 * ∑ i ∈ Finset.range n, (A i : ℚ)
            - 111 / 20 * ∑ i ∈ Finset.range n, (S i : ℚ)
            + (Phi n - Phi 0) := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
            ← Finset.mul_sum, ← Finset.mul_sum, htel]
  rw [hrewrite] at hsum
  linarith

/-- Finite ratio form: total A / total S <= 111/500 plus the
explicit Phi-range error.  The range bound `Phi u - Phi v <=
2749/100` is the table range [-19.75, 7.74], as an
explicit hypothesis. -/
theorem ratio_le {n : ℕ} {A S : ℕ → ℤ} {Phi : ℕ → ℚ}
    (hblock : ∀ i < n, (25 * A i - 6 * S i : ℚ) + 9 / 20 * S i
      + Phi (i + 1) - Phi i ≤ 0)
    (hrange : ∀ u v : ℕ, Phi u - Phi v ≤ 2749 / 100)
    (hSpos : 0 < ∑ i ∈ Finset.range n, (S i : ℚ)) :
    (∑ i ∈ Finset.range n, (A i : ℚ))
        / (∑ i ∈ Finset.range n, (S i : ℚ))
      ≤ 111 / 500
        + (2749 / 100)
          / (25 * ∑ i ∈ Finset.range n, (S i : ℚ)) := by
  have ht := telescope hblock
  have hr := hrange 0 n
  rw [div_le_iff₀ hSpos]
  have heq : (111 / 500
        + (2749 / 100)
          / (25 * ∑ i ∈ Finset.range n, (S i : ℚ)))
        * (∑ i ∈ Finset.range n, (S i : ℚ))
      = 111 / 500 * (∑ i ∈ Finset.range n, (S i : ℚ))
        + 2749 / 2500 := by
    have hT : (∑ i ∈ Finset.range n, (S i : ℚ)) ≠ 0 := ne_of_gt hSpos
    field_simp
    ring
  rw [heq]
  linarith [ht, hr]

/-- Gamma and route arithmetic: with A/S <= 111/500 and
log2(3) < 317/200 (explicit hypothesis form in the source),
Gamma = 1 / (1 - (A/S) * log2 3) <= 100000/64813 < 1.54291
(NOT < 1.54290), and route = (1/2) / (1 + Gamma) >=
64813/329626 > 0.19662 (not > 0.19663). -/
theorem gamma_route_arith :
    (111 / 500 : ℚ) * (317 / 200) = 35187 / 100000
      ∧ (1 : ℚ) / (1 - 35187 / 100000) = 100000 / 64813
      ∧ (100000 / 64813 : ℚ) < 154291 / 100000
      ∧ (1 / 2 : ℚ) / (1 + 100000 / 64813) = 64813 / 329626
      ∧ ¬ (100000 / 64813 : ℚ) < 154290 / 100000
      ∧ (19662 / 100000 : ℚ) < 64813 / 329626
      ∧ ¬ (19663 / 100000 : ℚ) < 64813 / 329626 := by
  norm_num

/-- mu = 9/20 improves mu = 89/200 (mu445, SplitMu445 landed
abstract-conditional).  The finite check of n-b6ca5bb08f itself
is a hypothesis of the source, not proved here. -/
theorem mu450_facts :
    (89 / 200 : ℚ) < 9 / 20
      ∧ (9 / 20 : ℚ) = 450 / 1000 := by
  norm_num

#print axioms telescope
#print axioms ratio_le
#print axioms gamma_route_arith
#print axioms mu450_facts

end SplitMu450
