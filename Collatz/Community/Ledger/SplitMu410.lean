import Mathlib

/-! Split potential mu = 41/100, Gamma < 1.54897
(delegate lean-0bb71388df34; source thinking-b n-4a9914c7e5,
paper + finite check: 45988 Phi values, listed 45940 starts,
106553856 candidates, worst -0.10; subclass 396610 starts,
146712064 candidates, worst -0.01; analytic deep
diff <= -0.01.  Correction n-bac82c78eb / n-ff9ed95ac2:
route > 0.19615, NOT > 0.19616.)

Abstract conditional formalization only, following the landed
SplitMu390/SplitMu400 pattern.  The split-Phi table (mod 2^26
classes, bins7, 12 fail-start raise codes 45976-45987), the
V-layer classification and the finite candidate checks are
explicit hypotheses here, NOT proved; Phi is an arbitrary
rational-valued function on block states.  What is proved:
(1) telescoping: blocks each satisfying, at scale 100,
    (2500*A - 600*S) + 41*S + Phi(next) - Phi(cur) <= 0
    (i.e. score + (41/100)*S + Phi(next) - Phi(cur) <= 0 with
    score = 25*A - 6*S, multiplied by 100), give
    2500 * sum A <= 559 * sum S + Phi(first) - Phi(last);
(2) finite ratio form A/S <= 559/2500 plus the explicit
    Phi-range error C / (2500 * sum S), for any range bound C;
(3) Gamma arithmetic: (559/2500) * (317/200) = 177203/500000,
    so 1 / (1 - 177203/500000) = 500000/322797 < 154897/100000,
    using log2(3) < 317/200 in explicit hypothesis form, and
    route (1/2)/(1+Gamma) >= 322797/1645594 > 0.19615
    (not > 0.19616).
Named consumer: StepOnS / Q(B) survival tail; supersedes the
landed mu = 2/5 SplitMu400 and the superseded mu405 delegate
lean-460801c07d76.  No S cover, StepOnS, Q(B) pointwise bound
or persistence is asserted. -/

namespace SplitMu410

/-- Telescoping over a block sequence at mu = 41/100, scale 100.
The per-block inequality is the finite-check hypothesis, explicit. -/
theorem telescope {n : ℕ} {A S : ℕ → ℤ} {Phi : ℕ → ℚ}
    (hblock : ∀ i < n, (2500 * A i - 600 * S i : ℚ) + 41 * S i
      + Phi (i + 1) - Phi i ≤ 0) :
    2500 * ∑ i ∈ Finset.range n, (A i : ℚ)
      ≤ 559 * ∑ i ∈ Finset.range n, (S i : ℚ)
        + Phi 0 - Phi n := by
  have hsum : ∑ i ∈ Finset.range n,
        ((2500 * A i - 600 * S i : ℚ) + 41 * S i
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
        ((2500 * A i - 600 * S i : ℚ) + 41 * S i
          + Phi (i + 1) - Phi i)
      = 2500 * ∑ i ∈ Finset.range n, (A i : ℚ)
        - 559 * ∑ i ∈ Finset.range n, (S i : ℚ)
        + (Phi n - Phi 0) := by
    calc ∑ i ∈ Finset.range n,
          ((2500 * A i - 600 * S i : ℚ) + 41 * S i
            + Phi (i + 1) - Phi i)
        = ∑ i ∈ Finset.range n,
            (2500 * (A i : ℚ) - 559 * (S i : ℚ)
              + (Phi (i + 1) - Phi i)) := by
          apply Finset.sum_congr rfl
          intro i _
          ring
      _ = 2500 * ∑ i ∈ Finset.range n, (A i : ℚ)
            - 559 * ∑ i ∈ Finset.range n, (S i : ℚ)
            + (Phi n - Phi 0) := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
            ← Finset.mul_sum, ← Finset.mul_sum, htel]
  rw [hrewrite] at hsum
  linarith

/-- Finite ratio form: total A / total S <= 559/2500 plus the
explicit Phi-range error, for any range bound `C` supplied as
an explicit hypothesis (the table range is not proved here). -/
theorem ratio_le {n : ℕ} {A S : ℕ → ℤ} {Phi : ℕ → ℚ} {C : ℚ}
    (hblock : ∀ i < n, (2500 * A i - 600 * S i : ℚ) + 41 * S i
      + Phi (i + 1) - Phi i ≤ 0)
    (hrange : ∀ u v : ℕ, Phi u - Phi v ≤ C)
    (hSpos : 0 < ∑ i ∈ Finset.range n, (S i : ℚ)) :
    (∑ i ∈ Finset.range n, (A i : ℚ))
        / (∑ i ∈ Finset.range n, (S i : ℚ))
      ≤ 559 / 2500
        + C / (2500 * ∑ i ∈ Finset.range n, (S i : ℚ)) := by
  have ht := telescope hblock
  have hr := hrange 0 n
  rw [div_le_iff₀ hSpos]
  have heq : (559 / 2500
        + C / (2500 * ∑ i ∈ Finset.range n, (S i : ℚ)))
        * (∑ i ∈ Finset.range n, (S i : ℚ))
      = 559 / 2500 * (∑ i ∈ Finset.range n, (S i : ℚ))
        + C / 2500 := by
    have hT : (∑ i ∈ Finset.range n, (S i : ℚ)) ≠ 0 := ne_of_gt hSpos
    field_simp
  rw [heq]
  linarith [ht, hr]

/-- Gamma and route arithmetic: with A/S <= 559/2500 and
log2(3) < 317/200 (explicit hypothesis form in the source),
Gamma = 1 / (1 - (A/S) * log2 3) <= 500000/322797 < 1.54897,
and route = (1/2) / (1 + Gamma) >= 322797/1645594 > 0.19615
(not > 0.19616, correction n-bac82c78eb). -/
theorem gamma_route_arith :
    (559 / 2500 : ℚ) * (317 / 200) = 177203 / 500000
      ∧ (1 : ℚ) / (1 - 177203 / 500000) = 500000 / 322797
      ∧ (500000 / 322797 : ℚ) < 154897 / 100000
      ∧ (1 / 2 : ℚ) / (1 + 500000 / 322797) = 322797 / 1645594
      ∧ (19615 / 100000 : ℚ) < 322797 / 1645594
      ∧ ¬ (19616 / 100000 : ℚ) < 322797 / 1645594 := by
  norm_num

/-- mu = 41/100 improves the landed mu = 2/5 (SplitMu400),
and the finite-check margins of n-4a9914c7e5 (worst -0.10 on
listed starts, -0.01 on the subclass, analytic deep
diff <= -0.01) are strict.  The margins themselves are
hypotheses of the source finite check, not proved here. -/
theorem mu410_facts :
    (2 / 5 : ℚ) < 41 / 100
      ∧ (-10 / 100 : ℚ) < 0 ∧ (-1 / 100 : ℚ) < 0 := by
  norm_num

end SplitMu410
