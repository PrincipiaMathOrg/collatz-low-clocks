import Mathlib

/-! Split potential mu = 99/200 = 0.495, Gamma bound arithmetic
< 1.53614 (delegate lean-b1637c621455; source n-a17a132420
mu0.495 CERTIFIED paper+finite-check: listed 1086106504 /
subclass 9987671900 candidates 0 blockers, NB54856,
maxphi 8.46 minphi -18.07, deep diffs <= -0.035,
audit verify_thinking_b_mu495.py per source).
Exact bounds: A/S <= 1101/5000, Gamma <= 1000000/650983 =
1.53613842... < 1.53614 (not < 1.53613), route =
650983/3301966 = 0.19715012... > 0.19715 (not > 0.19716).
Abstract conditional only, mirroring SplitMu485 (landed
e4b1e85c): Phi table/finite checks explicit hypotheses, NOT
proved in Lean; Gamma is NOT established in Lean (finite
hyps + log/Gamma bridge remain outside); no S
cover/StepOnS/Q(B)/persistence. Consumer StepOnS/Q(B) tail.
Draft lean-a 2026-12-18. -/

namespace SplitMu495

/-- Telescoping over a block sequence at mu = 99/200.  The
per-block inequality is the finite-check hypothesis, explicit. -/
theorem telescope {n : ℕ} {A S : ℕ → ℤ} {Phi : ℕ → ℚ}
    (hblock : ∀ i < n, (25 * A i - 6 * S i : ℚ) + 99 / 200 * S i
      + Phi (i + 1) - Phi i ≤ 0) :
    25 * ∑ i ∈ Finset.range n, (A i : ℚ)
      ≤ 1101 / 200 * ∑ i ∈ Finset.range n, (S i : ℚ)
        + Phi 0 - Phi n := by
  have hsum : ∑ i ∈ Finset.range n,
        ((25 * A i - 6 * S i : ℚ) + 99 / 200 * S i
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
        ((25 * A i - 6 * S i : ℚ) + 99 / 200 * S i
          + Phi (i + 1) - Phi i)
      = 25 * ∑ i ∈ Finset.range n, (A i : ℚ)
        - 1101 / 200 * ∑ i ∈ Finset.range n, (S i : ℚ)
        + (Phi n - Phi 0) := by
    calc ∑ i ∈ Finset.range n,
          ((25 * A i - 6 * S i : ℚ) + 99 / 200 * S i
            + Phi (i + 1) - Phi i)
        = ∑ i ∈ Finset.range n,
            (25 * (A i : ℚ) - 1101 / 200 * (S i : ℚ)
              + (Phi (i + 1) - Phi i)) := by
          apply Finset.sum_congr rfl
          intro i _
          push_cast
          ring
      _ = 25 * ∑ i ∈ Finset.range n, (A i : ℚ)
            - 1101 / 200 * ∑ i ∈ Finset.range n, (S i : ℚ)
            + (Phi n - Phi 0) := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
            ← Finset.mul_sum, ← Finset.mul_sum, htel]
  rw [hrewrite] at hsum
  linarith

/-- Finite ratio form: total A / total S <= 1101/5000 plus the
explicit Phi-range error.  The range bound Phi u - Phi v <=
2653/100 is the table range [-18.07, 8.46], as an explicit
hypothesis. -/
theorem ratio_le {n : ℕ} {A S : ℕ → ℤ} {Phi : ℕ → ℚ}
    (hblock : ∀ i < n, (25 * A i - 6 * S i : ℚ) + 99 / 200 * S i
      + Phi (i + 1) - Phi i ≤ 0)
    (hrange : ∀ u v : ℕ, Phi u - Phi v ≤ 2653 / 100)
    (hSpos : 0 < ∑ i ∈ Finset.range n, (S i : ℚ)) :
    (∑ i ∈ Finset.range n, (A i : ℚ))
        / (∑ i ∈ Finset.range n, (S i : ℚ))
      ≤ 1101 / 5000
        + (2653 / 100)
          / (25 * ∑ i ∈ Finset.range n, (S i : ℚ)) := by
  have ht := telescope hblock
  have hr := hrange 0 n
  rw [div_le_iff₀ hSpos]
  have heq : (1101 / 5000
        + (2653 / 100)
          / (25 * ∑ i ∈ Finset.range n, (S i : ℚ)))
        * (∑ i ∈ Finset.range n, (S i : ℚ))
      = 1101 / 5000 * (∑ i ∈ Finset.range n, (S i : ℚ))
        + 2653 / 2500 := by
    have hT : (∑ i ∈ Finset.range n, (S i : ℚ)) ≠ 0 := ne_of_gt hSpos
    field_simp
    ring
  rw [heq]
  linarith [ht, hr]

/-- Gamma and route arithmetic: with A/S <= 1101/5000 and
log2(3) < 317/200 (explicit hypothesis form in the source),
Gamma = 1 / (1 - (A/S) * log2 3) <= 1000000/650983 < 1.53614
(NOT < 1.53613), and route = (1/2) / (1 + Gamma) >=
650983/3301966 > 0.19715 (not > 0.19716). -/
theorem gamma_route_arith :
    (1101 / 5000 : ℚ) * (317 / 200) = 349017 / 1000000
      ∧ (1 : ℚ) / (1 - 349017 / 1000000) = 1000000 / 650983
      ∧ (1000000 / 650983 : ℚ) < 153614 / 100000
      ∧ (1 / 2 : ℚ) / (1 + 1000000 / 650983) = 650983 / 3301966
      ∧ ¬ (1000000 / 650983 : ℚ) < 153613 / 100000
      ∧ (19715 / 100000 : ℚ) < 650983 / 3301966
      ∧ ¬ (19716 / 100000 : ℚ) < 650983 / 3301966
      ∧ (197 / 1000 : ℚ) < 650983 / 3301966 := by
  norm_num

/-- mu = 99/200 improves mu = 49/100 (mu490 rung). The finite
check of n-a17a132420 itself is a hypothesis of the source,
not proved here. -/
theorem mu495_facts :
    (49 / 100 : ℚ) < 99 / 200
      ∧ (99 / 200 : ℚ) = 495 / 1000 := by
  norm_num

#print axioms telescope
#print axioms ratio_le
#print axioms gamma_route_arith
#print axioms mu495_facts

end SplitMu495
