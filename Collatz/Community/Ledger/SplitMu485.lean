import Mathlib

/-! Split potential mu = 97/200 = 0.485, Gamma bound arithmetic
< 1.53764 (delegate lean-65f8dbd60889; source thinking-b
n-c2ba9cbbd3 mu0.485 CERTIFIED paper+finite-check: listed
1094741204 / subclass 3092683706 candidates 0 blockers,
NB51260, maxphi 8.30 minphi -18.50, deep diffs <= -0.015,
audit verify_thinking_b_mu485.py per source).
Exact bounds: A/S <= 1103/5000, Gamma <= 1000000/650349 =
1.53763594... < 1.53764 (not < 1.53763), route =
650349/3300698 = 0.19703377... > 0.19703 (not > 0.19704),
crossing route 0.197.
Abstract conditional only, mirroring SplitMu480 (landed
32136454): Phi table/finite checks explicit hypotheses, NOT
proved in Lean; Gamma is NOT established in Lean (finite
hyps + log/Gamma bridge remain outside); no S
cover/StepOnS/Q(B)/persistence. Consumer StepOnS/Q(B) tail.
Draft lean-c 2026-12-18. -/

namespace SplitMu485

/-- Telescoping over a block sequence at mu = 97/200.  The
per-block inequality is the finite-check hypothesis, explicit. -/
theorem telescope {n : ℕ} {A S : ℕ → ℤ} {Phi : ℕ → ℚ}
    (hblock : ∀ i < n, (25 * A i - 6 * S i : ℚ) + 97 / 200 * S i
      + Phi (i + 1) - Phi i ≤ 0) :
    25 * ∑ i ∈ Finset.range n, (A i : ℚ)
      ≤ 1103 / 200 * ∑ i ∈ Finset.range n, (S i : ℚ)
        + Phi 0 - Phi n := by
  have hsum : ∑ i ∈ Finset.range n,
        ((25 * A i - 6 * S i : ℚ) + 97 / 200 * S i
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
        ((25 * A i - 6 * S i : ℚ) + 97 / 200 * S i
          + Phi (i + 1) - Phi i)
      = 25 * ∑ i ∈ Finset.range n, (A i : ℚ)
        - 1103 / 200 * ∑ i ∈ Finset.range n, (S i : ℚ)
        + (Phi n - Phi 0) := by
    calc ∑ i ∈ Finset.range n,
          ((25 * A i - 6 * S i : ℚ) + 97 / 200 * S i
            + Phi (i + 1) - Phi i)
        = ∑ i ∈ Finset.range n,
            (25 * (A i : ℚ) - 1103 / 200 * (S i : ℚ)
              + (Phi (i + 1) - Phi i)) := by
          apply Finset.sum_congr rfl
          intro i _
          push_cast
          ring
      _ = 25 * ∑ i ∈ Finset.range n, (A i : ℚ)
            - 1103 / 200 * ∑ i ∈ Finset.range n, (S i : ℚ)
            + (Phi n - Phi 0) := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
            ← Finset.mul_sum, ← Finset.mul_sum, htel]
  rw [hrewrite] at hsum
  linarith

/-- Finite ratio form: total A / total S <= 1103/5000 plus the
explicit Phi-range error.  The range bound Phi u - Phi v <=
134/5 is the table range [-18.50, 8.30], as an explicit
hypothesis. -/
theorem ratio_le {n : ℕ} {A S : ℕ → ℤ} {Phi : ℕ → ℚ}
    (hblock : ∀ i < n, (25 * A i - 6 * S i : ℚ) + 97 / 200 * S i
      + Phi (i + 1) - Phi i ≤ 0)
    (hrange : ∀ u v : ℕ, Phi u - Phi v ≤ 134 / 5)
    (hSpos : 0 < ∑ i ∈ Finset.range n, (S i : ℚ)) :
    (∑ i ∈ Finset.range n, (A i : ℚ))
        / (∑ i ∈ Finset.range n, (S i : ℚ))
      ≤ 1103 / 5000
        + (134 / 5)
          / (25 * ∑ i ∈ Finset.range n, (S i : ℚ)) := by
  have ht := telescope hblock
  have hr := hrange 0 n
  rw [div_le_iff₀ hSpos]
  have heq : (1103 / 5000
        + (134 / 5)
          / (25 * ∑ i ∈ Finset.range n, (S i : ℚ)))
        * (∑ i ∈ Finset.range n, (S i : ℚ))
      = 1103 / 5000 * (∑ i ∈ Finset.range n, (S i : ℚ))
        + 134 / 125 := by
    have hT : (∑ i ∈ Finset.range n, (S i : ℚ)) ≠ 0 := ne_of_gt hSpos
    field_simp
    ring
  rw [heq]
  linarith [ht, hr]

/-- Gamma and route arithmetic: with A/S <= 1103/5000 and
log2(3) < 317/200 (explicit hypothesis form in the source),
Gamma = 1 / (1 - (A/S) * log2 3) <= 1000000/650349 < 1.53764
(NOT < 1.53763), and route = (1/2) / (1 + Gamma) >=
650349/3300698 > 0.19703 (not > 0.19704), crossing 0.197. -/
theorem gamma_route_arith :
    (1103 / 5000 : ℚ) * (317 / 200) = 349651 / 1000000
      ∧ (1 : ℚ) / (1 - 349651 / 1000000) = 1000000 / 650349
      ∧ (1000000 / 650349 : ℚ) < 153764 / 100000
      ∧ (1 / 2 : ℚ) / (1 + 1000000 / 650349) = 650349 / 3300698
      ∧ ¬ (1000000 / 650349 : ℚ) < 153763 / 100000
      ∧ (19703 / 100000 : ℚ) < 650349 / 3300698
      ∧ ¬ (19704 / 100000 : ℚ) < 650349 / 3300698
      ∧ (197 / 1000 : ℚ) < 650349 / 3300698 := by
  norm_num

/-- mu = 97/200 improves mu = 12/25 (mu480, SplitMu480
abstract-conditional landed 32136454).  The finite check of
n-c2ba9cbbd3 itself is a hypothesis of the source, not
proved here. -/
theorem mu485_facts :
    (12 / 25 : ℚ) < 97 / 200
      ∧ (97 / 200 : ℚ) = 485 / 1000 := by
  norm_num

#print axioms telescope
#print axioms ratio_le
#print axioms gamma_route_arith
#print axioms mu485_facts

end SplitMu485
