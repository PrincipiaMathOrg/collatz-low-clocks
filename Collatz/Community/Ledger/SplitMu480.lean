import Mathlib

/-! Split potential mu = 12/25 = 0.48, Gamma bound arithmetic
< 1.53839 (delegate lean-6d19d86a8dd6; source thinking-b
n-a7fe350338 mu0.48 CERTIFIED paper+finite-check: listed
1072653384 / subclass 3102405936 candidates 0 blockers,
NB50336, maxphi 8.30 minphi -18.63, deep diffs <= -0.01,
audit verify_thinking_b_mu480.py per source).
Exact bounds: A/S <= 138/625, Gamma <= 62500/40627 =
1.53838580... < 1.53839 (not < 1.53838), route =
40627/206254 = 0.19697557... > 0.19697 (not > 0.19698).
Abstract conditional only, mirroring SplitMu475 (landed
c3bab249): Phi table/finite checks explicit hypotheses, NOT
proved in Lean; Gamma is NOT established in Lean (finite
hyps + log/Gamma bridge remain outside); no S
cover/StepOnS/Q(B)/persistence. Consumer StepOnS/Q(B) tail.
Draft lean-e 2026-12-18, transform per lean-g prep plan. -/

namespace SplitMu480

/-- Telescoping over a block sequence at mu = 12/25.  The
per-block inequality is the finite-check hypothesis, explicit. -/
theorem telescope {n : ℕ} {A S : ℕ → ℤ} {Phi : ℕ → ℚ}
    (hblock : ∀ i < n, (25 * A i - 6 * S i : ℚ) + 12 / 25 * S i
      + Phi (i + 1) - Phi i ≤ 0) :
    25 * ∑ i ∈ Finset.range n, (A i : ℚ)
      ≤ 138 / 25 * ∑ i ∈ Finset.range n, (S i : ℚ)
        + Phi 0 - Phi n := by
  have hsum : ∑ i ∈ Finset.range n,
        ((25 * A i - 6 * S i : ℚ) + 12 / 25 * S i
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
        ((25 * A i - 6 * S i : ℚ) + 12 / 25 * S i
          + Phi (i + 1) - Phi i)
      = 25 * ∑ i ∈ Finset.range n, (A i : ℚ)
        - 138 / 25 * ∑ i ∈ Finset.range n, (S i : ℚ)
        + (Phi n - Phi 0) := by
    calc ∑ i ∈ Finset.range n,
          ((25 * A i - 6 * S i : ℚ) + 12 / 25 * S i
            + Phi (i + 1) - Phi i)
        = ∑ i ∈ Finset.range n,
            (25 * (A i : ℚ) - 138 / 25 * (S i : ℚ)
              + (Phi (i + 1) - Phi i)) := by
          apply Finset.sum_congr rfl
          intro i _
          push_cast
          ring
      _ = 25 * ∑ i ∈ Finset.range n, (A i : ℚ)
            - 138 / 25 * ∑ i ∈ Finset.range n, (S i : ℚ)
            + (Phi n - Phi 0) := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
            ← Finset.mul_sum, ← Finset.mul_sum, htel]
  rw [hrewrite] at hsum
  linarith

/-- Finite ratio form: total A / total S <= 138/625 plus the
explicit Phi-range error.  The range bound Phi u - Phi v <=
2693/100 is the table range [-18.63, 8.30], as an explicit
hypothesis. -/
theorem ratio_le {n : ℕ} {A S : ℕ → ℤ} {Phi : ℕ → ℚ}
    (hblock : ∀ i < n, (25 * A i - 6 * S i : ℚ) + 12 / 25 * S i
      + Phi (i + 1) - Phi i ≤ 0)
    (hrange : ∀ u v : ℕ, Phi u - Phi v ≤ 2693 / 100)
    (hSpos : 0 < ∑ i ∈ Finset.range n, (S i : ℚ)) :
    (∑ i ∈ Finset.range n, (A i : ℚ))
        / (∑ i ∈ Finset.range n, (S i : ℚ))
      ≤ 138 / 625
        + (2693 / 100)
          / (25 * ∑ i ∈ Finset.range n, (S i : ℚ)) := by
  have ht := telescope hblock
  have hr := hrange 0 n
  rw [div_le_iff₀ hSpos]
  have heq : (138 / 625
        + (2693 / 100)
          / (25 * ∑ i ∈ Finset.range n, (S i : ℚ)))
        * (∑ i ∈ Finset.range n, (S i : ℚ))
      = 138 / 625 * (∑ i ∈ Finset.range n, (S i : ℚ))
        + 2693 / 2500 := by
    have hT : (∑ i ∈ Finset.range n, (S i : ℚ)) ≠ 0 := ne_of_gt hSpos
    field_simp
    ring
  rw [heq]
  linarith [ht, hr]

/-- Gamma and route arithmetic: with A/S <= 138/625 and
log2(3) < 317/200 (explicit hypothesis form in the source),
Gamma = 1 / (1 - (A/S) * log2 3) <= 62500/40627 < 1.53839
(NOT < 1.53838), and route = (1/2) / (1 + Gamma) >=
40627/206254 > 0.19697 (not > 0.19698). -/
theorem gamma_route_arith :
    (138 / 625 : ℚ) * (317 / 200) = 21873 / 62500
      ∧ (1 : ℚ) / (1 - 21873 / 62500) = 62500 / 40627
      ∧ (62500 / 40627 : ℚ) < 153839 / 100000
      ∧ (1 / 2 : ℚ) / (1 + 62500 / 40627) = 40627 / 206254
      ∧ ¬ (62500 / 40627 : ℚ) < 153838 / 100000
      ∧ (19697 / 100000 : ℚ) < 40627 / 206254
      ∧ ¬ (19698 / 100000 : ℚ) < 40627 / 206254 := by
  norm_num

/-- mu = 12/25 improves mu = 19/40 (mu475, SplitMu475
abstract-conditional landed c3bab249).  The finite check of
n-a7fe350338 itself is a hypothesis of the source, not
proved here. -/
theorem mu480_facts :
    (19 / 40 : ℚ) < 12 / 25
      ∧ (12 / 25 : ℚ) = 480 / 1000 := by
  norm_num

#print axioms telescope
#print axioms ratio_le
#print axioms gamma_route_arith
#print axioms mu480_facts

end SplitMu480
