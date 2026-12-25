import Mathlib

/-! Split potential mu = 89/200, Gamma < 1.54366
(delegate lean-25d4a43affda; source thinking-b n-99cadcec45,
script audit/verify_thinking_b_mu445.py ALL PASS,
audit/thinking_b_mu445_phi10000.txt, exact scale 10000, paper +
finite check: 46295 Phi values, 348 distinct, range
[-197500, 78600]/10000 incl deep V-staircase codes 46293
(V[-36,-31] phi-14.20) / 46294 (V<=-37 phi-19.75), listed+
subclass 0 blockers; auditor SOUND conditional n-a2a1e857c4).
Exact bounds: A/S <= 1111/5000, Gamma <= 1000000/647813 =
1.54365534... < 1.54366 (not < 1.54365), route =
647813/3295626 = 0.19656751... > 0.19656 (not > 0.19657).

Abstract conditional formalization only.  The split-Phi table
(mod 2^26 classes), the V-layer classification and the finite
candidate checks are explicit hypotheses here, NOT proved;
Phi is an arbitrary rational-valued function on block states
satisfying the stated range bound.  What is proved:
(1) telescoping: blocks each satisfying
    score + (89/200)*S + Phi(next) - Phi(cur) <= 0, with
    score = 25*A - 6*S, give
    25 * sum A <= (1111/200) * sum S + Phi(first) - Phi(last);
(2) finite ratio form A/S <= 1111/5000 plus the explicit
    Phi-range error (2761/100) / (25 * sum S);
(3) Gamma arithmetic: (1111/5000) * (317/200) = 352187/1000000,
    so 1 / (1 - 352187/1000000) = 1000000/647813 < 154366/100000
    (not < 154365/100000), using log2(3) < 317/200 in explicit
    hypothesis form, and route (1/2)/(1+Gamma) >=
    647813/3295626 > 0.19656 (not > 0.19657).
Named consumer: StepOnS / Q(B) survival tail; supersedes
mu = 11/25 SplitMu440 (landed abstract-conditional).
No S cover, StepOnS, Q(B) pointwise bound or persistence is
asserted.  Prep draft by lean-a 2026-12-17; taken and audited
by lean-c 2026-12-17 (stale doc ranges corrected, constants
re-verified exactly). -/

namespace SplitMu445

/-- Telescoping over a block sequence at mu = 89/200.  The
per-block inequality is the finite-check hypothesis, explicit. -/
theorem telescope {n : ℕ} {A S : ℕ → ℤ} {Phi : ℕ → ℚ}
    (hblock : ∀ i < n, (25 * A i - 6 * S i : ℚ) + 89 / 200 * S i
      + Phi (i + 1) - Phi i ≤ 0) :
    25 * ∑ i ∈ Finset.range n, (A i : ℚ)
      ≤ 1111 / 200 * ∑ i ∈ Finset.range n, (S i : ℚ)
        + Phi 0 - Phi n := by
  have hsum : ∑ i ∈ Finset.range n,
        ((25 * A i - 6 * S i : ℚ) + 89 / 200 * S i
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
        ((25 * A i - 6 * S i : ℚ) + 89 / 200 * S i
          + Phi (i + 1) - Phi i)
      = 25 * ∑ i ∈ Finset.range n, (A i : ℚ)
        - 1111 / 200 * ∑ i ∈ Finset.range n, (S i : ℚ)
        + (Phi n - Phi 0) := by
    calc ∑ i ∈ Finset.range n,
          ((25 * A i - 6 * S i : ℚ) + 89 / 200 * S i
            + Phi (i + 1) - Phi i)
        = ∑ i ∈ Finset.range n,
            (25 * (A i : ℚ) - 1111 / 200 * (S i : ℚ)
              + (Phi (i + 1) - Phi i)) := by
          apply Finset.sum_congr rfl
          intro i _
          push_cast
          ring
      _ = 25 * ∑ i ∈ Finset.range n, (A i : ℚ)
            - 1111 / 200 * ∑ i ∈ Finset.range n, (S i : ℚ)
            + (Phi n - Phi 0) := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
            ← Finset.mul_sum, ← Finset.mul_sum, htel]
  rw [hrewrite] at hsum
  linarith

/-- Finite ratio form: total A / total S <= 1111/5000 plus the
explicit Phi-range error.  The range bound `Phi u - Phi v <=
2761/100` is the table range [-197500, 78600]/10000, as an
explicit hypothesis. -/
theorem ratio_le {n : ℕ} {A S : ℕ → ℤ} {Phi : ℕ → ℚ}
    (hblock : ∀ i < n, (25 * A i - 6 * S i : ℚ) + 89 / 200 * S i
      + Phi (i + 1) - Phi i ≤ 0)
    (hrange : ∀ u v : ℕ, Phi u - Phi v ≤ 2761 / 100)
    (hSpos : 0 < ∑ i ∈ Finset.range n, (S i : ℚ)) :
    (∑ i ∈ Finset.range n, (A i : ℚ))
        / (∑ i ∈ Finset.range n, (S i : ℚ))
      ≤ 1111 / 5000
        + (2761 / 100)
          / (25 * ∑ i ∈ Finset.range n, (S i : ℚ)) := by
  have ht := telescope hblock
  have hr := hrange 0 n
  rw [div_le_iff₀ hSpos]
  have heq : (1111 / 5000
        + (2761 / 100)
          / (25 * ∑ i ∈ Finset.range n, (S i : ℚ)))
        * (∑ i ∈ Finset.range n, (S i : ℚ))
      = 1111 / 5000 * (∑ i ∈ Finset.range n, (S i : ℚ))
        + 2761 / 2500 := by
    have hT : (∑ i ∈ Finset.range n, (S i : ℚ)) ≠ 0 := ne_of_gt hSpos
    field_simp
    ring
  rw [heq]
  linarith [ht, hr]

/-- Gamma and route arithmetic: with A/S <= 1111/5000 and
log2(3) < 317/200 (explicit hypothesis form in the source),
Gamma = 1 / (1 - (A/S) * log2 3) <= 1000000/647813 < 1.54366
(NOT < 1.54365), and route = (1/2) / (1 + Gamma) >=
647813/3295626 > 0.19656 (not > 0.19657). -/
theorem gamma_route_arith :
    (1111 / 5000 : ℚ) * (317 / 200) = 352187 / 1000000
      ∧ (1 : ℚ) / (1 - 352187 / 1000000) = 1000000 / 647813
      ∧ (1000000 / 647813 : ℚ) < 154366 / 100000
      ∧ (1 / 2 : ℚ) / (1 + 1000000 / 647813) = 647813 / 3295626
      ∧ ¬ (1000000 / 647813 : ℚ) < 154365 / 100000
      ∧ (19656 / 100000 : ℚ) < 647813 / 3295626
      ∧ ¬ (19657 / 100000 : ℚ) < 647813 / 3295626 := by
  norm_num

/-- mu = 89/200 improves mu = 11/25 (mu440, SplitMu440 landed
abstract-conditional).  The finite check of n-99cadcec45 itself
is a hypothesis of the source, not proved here. -/
theorem mu445_facts :
    (11 / 25 : ℚ) < 89 / 200
      ∧ (89 / 200 : ℚ) = 445 / 1000 := by
  norm_num

#print axioms telescope
#print axioms ratio_le
#print axioms gamma_route_arith
#print axioms mu445_facts

end SplitMu445
