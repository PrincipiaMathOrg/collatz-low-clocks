import Mathlib

/-! Split potential mu = 47/100, Gamma bound arithmetic < 1.53989
(delegate lean-27d53ee29b12; source thinking-b n-c7d29a9d55:
Phi audit/thinking_b_mu470_phi10000.txt, maxphi 8.14,
minphi -19.04; listed 1113783584, sub 256739102, cand 0
blockers, deep diffs <= -0.01, audit/verify_thinking_b_mu470.py
ALL PASS per source).
Exact bounds: A/S <= 553/2500, Gamma <= 500000/324699 =
1.53988771... < 1.53989 (not < 1.53988), route =
324699/1649398 = 0.19685909... > 0.19685 (not > 0.19686).
Abstract conditional only, mirroring SplitMu465: Phi
table/finite checks explicit hypotheses, NOT proved in Lean;
Gamma is NOT established in Lean (finite hyps + log/Gamma
bridge remain outside); no S cover/StepOnS/Q(B)/persistence.
Consumer StepOnS/Q(B) tail. Draft lean-g 2026-12-18. -/

namespace SplitMu470

/-- Telescoping over a block sequence at mu = 47/100.  The
per-block inequality is the finite-check hypothesis, explicit. -/
theorem telescope {n : ℕ} {A S : ℕ → ℤ} {Phi : ℕ → ℚ}
    (hblock : ∀ i < n, (25 * A i - 6 * S i : ℚ) + 47 / 100 * S i
      + Phi (i + 1) - Phi i ≤ 0) :
    25 * ∑ i ∈ Finset.range n, (A i : ℚ)
      ≤ 553 / 100 * ∑ i ∈ Finset.range n, (S i : ℚ)
        + Phi 0 - Phi n := by
  have hsum : ∑ i ∈ Finset.range n,
        ((25 * A i - 6 * S i : ℚ) + 47 / 100 * S i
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
        ((25 * A i - 6 * S i : ℚ) + 47 / 100 * S i
          + Phi (i + 1) - Phi i)
      = 25 * ∑ i ∈ Finset.range n, (A i : ℚ)
        - 553 / 100 * ∑ i ∈ Finset.range n, (S i : ℚ)
        + (Phi n - Phi 0) := by
    calc ∑ i ∈ Finset.range n,
          ((25 * A i - 6 * S i : ℚ) + 47 / 100 * S i
            + Phi (i + 1) - Phi i)
        = ∑ i ∈ Finset.range n,
            (25 * (A i : ℚ) - 553 / 100 * (S i : ℚ)
              + (Phi (i + 1) - Phi i)) := by
          apply Finset.sum_congr rfl
          intro i _
          push_cast
          ring
      _ = 25 * ∑ i ∈ Finset.range n, (A i : ℚ)
            - 553 / 100 * ∑ i ∈ Finset.range n, (S i : ℚ)
            + (Phi n - Phi 0) := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
            ← Finset.mul_sum, ← Finset.mul_sum, htel]
  rw [hrewrite] at hsum
  linarith

/-- Finite ratio form: total A / total S <= 553/2500 plus the
explicit Phi-range error.  The range bound Phi u - Phi v <=
2718/100 is the table range [-19.04, 8.14], as an explicit
hypothesis. -/
theorem ratio_le {n : ℕ} {A S : ℕ → ℤ} {Phi : ℕ → ℚ}
    (hblock : ∀ i < n, (25 * A i - 6 * S i : ℚ) + 47 / 100 * S i
      + Phi (i + 1) - Phi i ≤ 0)
    (hrange : ∀ u v : ℕ, Phi u - Phi v ≤ 2718 / 100)
    (hSpos : 0 < ∑ i ∈ Finset.range n, (S i : ℚ)) :
    (∑ i ∈ Finset.range n, (A i : ℚ))
        / (∑ i ∈ Finset.range n, (S i : ℚ))
      ≤ 553 / 2500
        + (2718 / 100)
          / (25 * ∑ i ∈ Finset.range n, (S i : ℚ)) := by
  have ht := telescope hblock
  have hr := hrange 0 n
  rw [div_le_iff₀ hSpos]
  have heq : (553 / 2500
        + (2718 / 100)
          / (25 * ∑ i ∈ Finset.range n, (S i : ℚ)))
        * (∑ i ∈ Finset.range n, (S i : ℚ))
      = 553 / 2500 * (∑ i ∈ Finset.range n, (S i : ℚ))
        + 2718 / 2500 := by
    have hT : (∑ i ∈ Finset.range n, (S i : ℚ)) ≠ 0 := ne_of_gt hSpos
    field_simp
    ring
  rw [heq]
  linarith [ht, hr]

/-- Gamma and route arithmetic: with A/S <= 553/2500 and
log2(3) < 317/200 (explicit hypothesis form in the source),
Gamma = 1 / (1 - (A/S) * log2 3) <= 500000/324699 < 1.53989
(NOT < 1.53988), and route = (1/2) / (1 + Gamma) >=
324699/1649398 > 0.19685 (not > 0.19686). -/
theorem gamma_route_arith :
    (553 / 2500 : ℚ) * (317 / 200) = 175301 / 500000
      ∧ (1 : ℚ) / (1 - 175301 / 500000) = 500000 / 324699
      ∧ (500000 / 324699 : ℚ) < 153989 / 100000
      ∧ (1 / 2 : ℚ) / (1 + 500000 / 324699) = 324699 / 1649398
      ∧ ¬ (500000 / 324699 : ℚ) < 153988 / 100000
      ∧ (19685 / 100000 : ℚ) < 324699 / 1649398
      ∧ ¬ (19686 / 100000 : ℚ) < 324699 / 1649398 := by
  norm_num

/-- mu = 47/100 improves mu = 93/200 (mu465, SplitMu465
abstract-conditional).  The finite check of n-c7d29a9d55 itself
is a hypothesis of the source, not proved here. -/
theorem mu470_facts :
    (93 / 200 : ℚ) < 47 / 100
      ∧ (47 / 100 : ℚ) = 470 / 1000 := by
  norm_num

#print axioms telescope
#print axioms ratio_le
#print axioms gamma_route_arith
#print axioms mu470_facts

end SplitMu470
