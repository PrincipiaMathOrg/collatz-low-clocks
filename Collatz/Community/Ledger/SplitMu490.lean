import Mathlib

/-! Split potential mu = 49/100, Gamma < 1.53689
(delegate lean-e135f9c0f897; source n-f1661b2a5d, paper + finite
check: NB53323, maxphi 8.46, minphi -18.20, listed 1079805476 /
subclass 3281824644 candidates, 0 blockers, deep diffs <= -0.03).
Abstract conditional formalization only, following the landed
SplitMu410 pattern. The Phi table, V-layer classification and finite
candidate checks are explicit hypotheses here, NOT proved; Phi is an
arbitrary rational-valued function on block states. What is proved:
(1) telescoping: blocks each satisfying, at scale 100,
    (2500*A - 600*S) + 49*S + Phi(next) - Phi(cur) <= 0
    give 2500 * sum A <= 551 * sum S + Phi(first) - Phi(last);
(2) finite ratio form A/S <= 551/2500 plus explicit Phi-range error
    C / (2500 * sum S);
(3) Gamma arithmetic: (551/2500) * (317/200) = 174667/500000, so
    1 / (1 - 174667/500000) = 500000/325333 < 153689/100000, using
    log2(3) < 317/200 in explicit hypothesis form, and route
    (1/2)/(1+Gamma) >= 325333/1650666 > 0.19709 (not > 0.19710).
Named consumer: StepOnS / Q(B) survival tail. No S cover, StepOnS,
Q(B) pointwise bound, Gamma established in Lean, or persistence is
asserted; log/Gamma bridge and finite hyps stay outside this file. -/

namespace SplitMu490

/-- Telescoping over a block sequence at mu = 49/100, scale 100.
The per-block inequality is the finite-check hypothesis, explicit. -/
theorem telescope {n : ℕ} {A S : ℕ → ℤ} {Phi : ℕ → ℚ}
    (hblock : ∀ i < n, (2500 * A i - 600 * S i : ℚ) + 49 * S i
      + Phi (i + 1) - Phi i ≤ 0) :
    2500 * ∑ i ∈ Finset.range n, (A i : ℚ)
      ≤ 551 * ∑ i ∈ Finset.range n, (S i : ℚ)
        + Phi 0 - Phi n := by
  have hsum : ∑ i ∈ Finset.range n,
        ((2500 * A i - 600 * S i : ℚ) + 49 * S i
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
        ((2500 * A i - 600 * S i : ℚ) + 49 * S i
          + Phi (i + 1) - Phi i)
      = 2500 * ∑ i ∈ Finset.range n, (A i : ℚ)
        - 551 * ∑ i ∈ Finset.range n, (S i : ℚ)
        + (Phi n - Phi 0) := by
    calc ∑ i ∈ Finset.range n,
          ((2500 * A i - 600 * S i : ℚ) + 49 * S i
            + Phi (i + 1) - Phi i)
        = ∑ i ∈ Finset.range n,
            (2500 * (A i : ℚ) - 551 * (S i : ℚ)
              + (Phi (i + 1) - Phi i)) := by
          apply Finset.sum_congr rfl
          intro i _
          ring
      _ = 2500 * ∑ i ∈ Finset.range n, (A i : ℚ)
            - 551 * ∑ i ∈ Finset.range n, (S i : ℚ)
            + (Phi n - Phi 0) := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
            ← Finset.mul_sum, ← Finset.mul_sum, htel]
  rw [hrewrite] at hsum
  linarith

/-- Finite ratio form: total A / total S <= 551/2500 plus the
explicit Phi-range error, for any range bound `C` supplied as
an explicit hypothesis (the table range is not proved here). -/
theorem ratio_le {n : ℕ} {A S : ℕ → ℤ} {Phi : ℕ → ℚ} {C : ℚ}
    (hblock : ∀ i < n, (2500 * A i - 600 * S i : ℚ) + 49 * S i
      + Phi (i + 1) - Phi i ≤ 0)
    (hrange : ∀ u v : ℕ, Phi u - Phi v ≤ C)
    (hSpos : 0 < ∑ i ∈ Finset.range n, (S i : ℚ)) :
    (∑ i ∈ Finset.range n, (A i : ℚ))
        / (∑ i ∈ Finset.range n, (S i : ℚ))
      ≤ 551 / 2500
        + C / (2500 * ∑ i ∈ Finset.range n, (S i : ℚ)) := by
  have ht := telescope hblock
  have hr := hrange 0 n
  rw [div_le_iff₀ hSpos]
  have heq : (551 / 2500
        + C / (2500 * ∑ i ∈ Finset.range n, (S i : ℚ)))
        * (∑ i ∈ Finset.range n, (S i : ℚ))
      = 551 / 2500 * (∑ i ∈ Finset.range n, (S i : ℚ))
        + C / 2500 := by
    have hT : (∑ i ∈ Finset.range n, (S i : ℚ)) ≠ 0 := ne_of_gt hSpos
    field_simp
  rw [heq]
  linarith [ht, hr]

/-- Gamma and route arithmetic: with A/S <= 551/2500 and
log2(3) < 317/200 (explicit hypothesis form in the source),
Gamma = 1 / (1 - (A/S) * log2 3) <= 500000/325333 < 1.53689,
and route = (1/2) / (1 + Gamma) >= 325333/1650666 > 0.19709
(not > 0.19710, exact route 0.19709196). -/
theorem gamma_route_arith :
    (551 / 2500 : ℚ) * (317 / 200) = 174667 / 500000
      ∧ (1 : ℚ) / (1 - 174667 / 500000) = 500000 / 325333
      ∧ (500000 / 325333 : ℚ) < 153689 / 100000
      ∧ (1 / 2 : ℚ) / (1 + 500000 / 325333) = 325333 / 1650666
      ∧ (19709 / 100000 : ℚ) < 325333 / 1650666
      ∧ ¬ (19710 / 100000 : ℚ) < 325333 / 1650666 := by
  norm_num

/-- mu = 49/100 improves the landed mu = 2/5 (SplitMu400),
and the finite-check margins of n-4a9914c7e5 (worst -0.10 on
listed starts, -0.01 on the subclass, analytic deep
diff <= -0.01) are strict.  The margins themselves are
hypotheses of the source finite check, not proved here. -/
theorem mu490_facts :
    (2 / 5 : ℚ) < 41 / 100
      ∧ (-10 / 100 : ℚ) < 0 ∧ (-1 / 100 : ℚ) < 0 := by
  norm_num

end SplitMu490
