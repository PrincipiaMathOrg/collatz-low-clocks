import Mathlib

/-! Split potential mu = 19/40 = 0.475, Gamma bound arithmetic
< 1.53914 (delegate lean-72eacb01557c; source thinking-b
n-01a0f81893: listed 45940 starts 1118074888 cand 0 blockers,
subclass 396619 starts 3027851774 cand 0 blockers, NB47355
bins, phi maxphi 8.14 minphi -18.91, deep diffs <= -0.015,
audit verify_thinking_b_mu475.py ALL PASS per source).
Exact bounds: A/S <= 221/1000, Gamma <= 200000/129943 =
1.53913639... < 1.53914 (not < 1.53913), route =
129943/659886 = 0.19691734... > 0.19691 (not > 0.19692).
Abstract conditional only, mirroring SplitMu470 (landed
f9edb6ae): Phi table/finite checks explicit hypotheses, NOT
proved in Lean; Gamma is NOT established in Lean (finite
hyps + log/Gamma bridge remain outside); no S
cover/StepOnS/Q(B)/persistence. Consumer StepOnS/Q(B) tail.
Draft lean-d 2026-12-18, transform per lean-g prep plan. -/

namespace SplitMu475

/-- Telescoping over a block sequence at mu = 19/40.  The
per-block inequality is the finite-check hypothesis, explicit. -/
theorem telescope {n : ℕ} {A S : ℕ → ℤ} {Phi : ℕ → ℚ}
    (hblock : ∀ i < n, (25 * A i - 6 * S i : ℚ) + 19 / 40 * S i
      + Phi (i + 1) - Phi i ≤ 0) :
    25 * ∑ i ∈ Finset.range n, (A i : ℚ)
      ≤ 221 / 40 * ∑ i ∈ Finset.range n, (S i : ℚ)
        + Phi 0 - Phi n := by
  have hsum : ∑ i ∈ Finset.range n,
        ((25 * A i - 6 * S i : ℚ) + 19 / 40 * S i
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
        ((25 * A i - 6 * S i : ℚ) + 19 / 40 * S i
          + Phi (i + 1) - Phi i)
      = 25 * ∑ i ∈ Finset.range n, (A i : ℚ)
        - 221 / 40 * ∑ i ∈ Finset.range n, (S i : ℚ)
        + (Phi n - Phi 0) := by
    calc ∑ i ∈ Finset.range n,
          ((25 * A i - 6 * S i : ℚ) + 19 / 40 * S i
            + Phi (i + 1) - Phi i)
        = ∑ i ∈ Finset.range n,
            (25 * (A i : ℚ) - 221 / 40 * (S i : ℚ)
              + (Phi (i + 1) - Phi i)) := by
          apply Finset.sum_congr rfl
          intro i _
          push_cast
          ring
      _ = 25 * ∑ i ∈ Finset.range n, (A i : ℚ)
            - 221 / 40 * ∑ i ∈ Finset.range n, (S i : ℚ)
            + (Phi n - Phi 0) := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
            ← Finset.mul_sum, ← Finset.mul_sum, htel]
  rw [hrewrite] at hsum
  linarith

/-- Finite ratio form: total A / total S <= 221/1000 plus the
explicit Phi-range error.  The range bound Phi u - Phi v <=
2705/100 is the table range [-18.91, 8.14], as an explicit
hypothesis. -/
theorem ratio_le {n : ℕ} {A S : ℕ → ℤ} {Phi : ℕ → ℚ}
    (hblock : ∀ i < n, (25 * A i - 6 * S i : ℚ) + 19 / 40 * S i
      + Phi (i + 1) - Phi i ≤ 0)
    (hrange : ∀ u v : ℕ, Phi u - Phi v ≤ 2705 / 100)
    (hSpos : 0 < ∑ i ∈ Finset.range n, (S i : ℚ)) :
    (∑ i ∈ Finset.range n, (A i : ℚ))
        / (∑ i ∈ Finset.range n, (S i : ℚ))
      ≤ 221 / 1000
        + (2705 / 100)
          / (25 * ∑ i ∈ Finset.range n, (S i : ℚ)) := by
  have ht := telescope hblock
  have hr := hrange 0 n
  rw [div_le_iff₀ hSpos]
  have heq : (221 / 1000
        + (2705 / 100)
          / (25 * ∑ i ∈ Finset.range n, (S i : ℚ)))
        * (∑ i ∈ Finset.range n, (S i : ℚ))
      = 221 / 1000 * (∑ i ∈ Finset.range n, (S i : ℚ))
        + 2705 / 2500 := by
    have hT : (∑ i ∈ Finset.range n, (S i : ℚ)) ≠ 0 := ne_of_gt hSpos
    field_simp
    ring
  rw [heq]
  linarith [ht, hr]

/-- Gamma and route arithmetic: with A/S <= 221/1000 and
log2(3) < 317/200 (explicit hypothesis form in the source),
Gamma = 1 / (1 - (A/S) * log2 3) <= 500000/324699 < 1.53914
(NOT < 1.53913), and route = (1/2) / (1 + Gamma) >=
324699/1649398 > 0.19691 (not > 0.19692). -/
theorem gamma_route_arith :
    (221 / 1000 : ℚ) * (317 / 200) = 70057 / 200000
      ∧ (1 : ℚ) / (1 - 70057 / 200000) = 200000 / 129943
      ∧ (200000 / 129943 : ℚ) < 153914 / 100000
      ∧ (1 / 2 : ℚ) / (1 + 200000 / 129943) = 129943 / 659886
      ∧ ¬ (200000 / 129943 : ℚ) < 153913 / 100000
      ∧ (19691 / 100000 : ℚ) < 129943 / 659886
      ∧ ¬ (19692 / 100000 : ℚ) < 129943 / 659886 := by
  norm_num

/-- mu = 19/40 improves mu = 47/100 (mu470, SplitMu470
abstract-conditional landed f9edb6ae).  The finite check of
n-01a0f81893 itself is a hypothesis of the source, not
proved here. -/
theorem mu475_facts :
    (47 / 100 : ℚ) < 19 / 40
      ∧ (19 / 40 : ℚ) = 475 / 1000 := by
  norm_num

#print axioms telescope
#print axioms ratio_le
#print axioms gamma_route_arith
#print axioms mu475_facts

end SplitMu475
