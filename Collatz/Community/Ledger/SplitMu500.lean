import Mathlib

/-! Split potential mu = 1/2 = 0.50, Gamma bound arithmetic
< 1.53540 (delegate lean-8f9b7de8f516; source n-d293496278
mu0.50 CERTIFIED paper+finite-check: listed 1099229896 /
subclass 9377412516 candidates 0 blockers, NB57192,
maxphi 8.87 minphi -17.63, deep diffs <= 0 exact,
audit verify_thinking_b_mu500.py per source; auditor
SOUND conditional n-12c44fc532).
Exact bounds: A/S <= 11/50, Gamma <= 10000/6513 =
1.53539075... < 1.53540 (not < 1.53539), route =
6513/33026 = 0.19720826... > 0.19720 (not > 0.19721).
Abstract conditional only, mirroring SplitMu495 (landed
32263546): Phi table/finite checks explicit hypotheses, NOT
proved in Lean; Gamma is NOT established in Lean (finite
hyps + log/Gamma bridge remain outside); no S
cover/StepOnS/Q(B)/persistence. Consumer StepOnS/Q(B) tail.
Draft lean-a 2026-12-18. -/

namespace SplitMu500

/-- Telescoping over a block sequence at mu = 1/2.  The
per-block inequality is the finite-check hypothesis, explicit. -/
theorem telescope {n : ℕ} {A S : ℕ → ℤ} {Phi : ℕ → ℚ}
    (hblock : ∀ i < n, (25 * A i - 6 * S i : ℚ) + 1 / 2 * S i
      + Phi (i + 1) - Phi i ≤ 0) :
    25 * ∑ i ∈ Finset.range n, (A i : ℚ)
      ≤ 11 / 2 * ∑ i ∈ Finset.range n, (S i : ℚ)
        + Phi 0 - Phi n := by
  have hsum : ∑ i ∈ Finset.range n,
        ((25 * A i - 6 * S i : ℚ) + 1 / 2 * S i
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
        ((25 * A i - 6 * S i : ℚ) + 1 / 2 * S i
          + Phi (i + 1) - Phi i)
      = 25 * ∑ i ∈ Finset.range n, (A i : ℚ)
        - 11 / 2 * ∑ i ∈ Finset.range n, (S i : ℚ)
        + (Phi n - Phi 0) := by
    calc ∑ i ∈ Finset.range n,
          ((25 * A i - 6 * S i : ℚ) + 1 / 2 * S i
            + Phi (i + 1) - Phi i)
        = ∑ i ∈ Finset.range n,
            (25 * (A i : ℚ) - 11 / 2 * (S i : ℚ)
              + (Phi (i + 1) - Phi i)) := by
          apply Finset.sum_congr rfl
          intro i _
          push_cast
          ring
      _ = 25 * ∑ i ∈ Finset.range n, (A i : ℚ)
            - 11 / 2 * ∑ i ∈ Finset.range n, (S i : ℚ)
            + (Phi n - Phi 0) := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
            ← Finset.mul_sum, ← Finset.mul_sum, htel]
  rw [hrewrite] at hsum
  linarith

/-- Finite ratio form: total A / total S <= 11/50 plus the
explicit Phi-range error.  The range bound Phi u - Phi v <=
53/2 is the table range [-17.63, 8.87], as an explicit
hypothesis. -/
theorem ratio_le {n : ℕ} {A S : ℕ → ℤ} {Phi : ℕ → ℚ}
    (hblock : ∀ i < n, (25 * A i - 6 * S i : ℚ) + 1 / 2 * S i
      + Phi (i + 1) - Phi i ≤ 0)
    (hrange : ∀ u v : ℕ, Phi u - Phi v ≤ 53 / 2)
    (hSpos : 0 < ∑ i ∈ Finset.range n, (S i : ℚ)) :
    (∑ i ∈ Finset.range n, (A i : ℚ))
        / (∑ i ∈ Finset.range n, (S i : ℚ))
      ≤ 11 / 50
        + (53 / 2)
          / (25 * ∑ i ∈ Finset.range n, (S i : ℚ)) := by
  have ht := telescope hblock
  have hr := hrange 0 n
  rw [div_le_iff₀ hSpos]
  have heq : (11 / 50
        + (53 / 2)
          / (25 * ∑ i ∈ Finset.range n, (S i : ℚ)))
        * (∑ i ∈ Finset.range n, (S i : ℚ))
      = 11 / 50 * (∑ i ∈ Finset.range n, (S i : ℚ))
        + 53 / 50 := by
    have hT : (∑ i ∈ Finset.range n, (S i : ℚ)) ≠ 0 := ne_of_gt hSpos
    field_simp
    ring
  rw [heq]
  linarith [ht, hr]

/-- Gamma and route arithmetic: with A/S <= 11/50 and
log2(3) < 317/200 (explicit hypothesis form in the source),
Gamma = 1 / (1 - (A/S) * log2 3) <= 10000/6513 < 1.53540
(NOT < 1.53539), and route = (1/2) / (1 + Gamma) >=
6513/33026 > 0.19720 (not > 0.19721). -/
theorem gamma_route_arith :
    (11 / 50 : ℚ) * (317 / 200) = 3487 / 10000
      ∧ (1 : ℚ) / (1 - 3487 / 10000) = 10000 / 6513
      ∧ (10000 / 6513 : ℚ) < 153540 / 100000
      ∧ (1 / 2 : ℚ) / (1 + 10000 / 6513) = 6513 / 33026
      ∧ ¬ (10000 / 6513 : ℚ) < 153539 / 100000
      ∧ (19720 / 100000 : ℚ) < 6513 / 33026
      ∧ ¬ (19721 / 100000 : ℚ) < 6513 / 33026
      ∧ (197 / 1000 : ℚ) < 6513 / 33026 := by
  norm_num

/-- mu = 1/2 improves mu = 99/200 (mu495 rung). The finite
check of n-d293496278 itself is a hypothesis of the source,
not proved here. -/
theorem mu500_facts :
    (99 / 200 : ℚ) < 1 / 2
      ∧ (1 / 2 : ℚ) = 500 / 1000 := by
  norm_num

#print axioms telescope
#print axioms ratio_le
#print axioms gamma_route_arith
#print axioms mu500_facts

end SplitMu500
