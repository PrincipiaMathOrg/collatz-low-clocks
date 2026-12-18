import Mathlib

/-! Split potential mu = 91/200, Gamma < 1.54215
(delegate lean-0b826b76f0df; source thinking-b n-2d85d372f6:
Phi audit/thinking_b_mu455_phi10000.txt, 46295 values x10000,
maxphi 7.74, min -19.75, bins NB46295, deep staircase codes
46293/46294; listed 45940 starts 1128190864 cand 0 blockers, subclass
396619 starts 4293671708 cand 0 blockers, deep analytic diffs <= -0.01).
Exact bounds: A/S <= 1109/5000, Gamma <= 1000000/648447 =
1.54214608... < 1.54215 (not < 1.54214), route =
648447/3296894 = 0.19668421... > 0.19668 (not > 0.19669).

Abstract conditional formalization only, in style of landed
SplitMu450.  The split-Phi table, V-layer classification and
finite candidate checks are explicit hypotheses here, NOT
proved; Phi is an arbitrary rational-valued function on block
states satisfying the stated range bound.  What is proved:
(1) telescoping: blocks each satisfying
    score + (91/200)*S + Phi(next) - Phi(cur) <= 0, with
    score = 25*A - 6*S, give
    25 * sum A <= (1109/200) * sum S + Phi(first) - Phi(last);
(2) finite ratio form A/S <= 1109/5000 plus explicit Phi-range
    error (2749/100) / (25 * sum S), range [7.74-(-19.75)];
(3) Gamma arithmetic: (1109/5000) * (317/200) = 351553/1000000,
    so 1 / (1 - 351553/1000000) = 1000000/648447 < 154215/100000
    (not < 154214/100000), using log2(3) < 317/200 in explicit
    hypothesis form, and route (1/2)/(1+Gamma) >=
    648447/3296894 > 0.19668 (not > 0.19669).
Named consumer: StepOnS / Q(B) survival tail; supersedes
mu = 9/20 SplitMu450 (landed abstract-conditional).
No S cover, StepOnS, Q(B) pointwise bound or persistence is
asserted.  The mu455 finite-check certification status is the
source's claim and is NOT asserted here; do not cite mu455 as
certified on the basis of this abstract-conditional file.  Draft lean-h 2026-12-17, constants exact-checked. -/

namespace SplitMu455

/-- Telescoping over a block sequence at mu = 91/200.  The
per-block inequality is the finite-check hypothesis, explicit. -/
theorem telescope {n : ℕ} {A S : ℕ → ℤ} {Phi : ℕ → ℚ}
    (hblock : ∀ i < n, (25 * A i - 6 * S i : ℚ) + 91 / 200 * S i
      + Phi (i + 1) - Phi i ≤ 0) :
    25 * ∑ i ∈ Finset.range n, (A i : ℚ)
      ≤ 1109 / 200 * ∑ i ∈ Finset.range n, (S i : ℚ)
        + Phi 0 - Phi n := by
  have hsum : ∑ i ∈ Finset.range n,
        ((25 * A i - 6 * S i : ℚ) + 91 / 200 * S i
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
        ((25 * A i - 6 * S i : ℚ) + 91 / 200 * S i
          + Phi (i + 1) - Phi i)
      = 25 * ∑ i ∈ Finset.range n, (A i : ℚ)
        - 1109 / 200 * ∑ i ∈ Finset.range n, (S i : ℚ)
        + (Phi n - Phi 0) := by
    calc ∑ i ∈ Finset.range n,
          ((25 * A i - 6 * S i : ℚ) + 91 / 200 * S i
            + Phi (i + 1) - Phi i)
        = ∑ i ∈ Finset.range n,
            (25 * (A i : ℚ) - 1109 / 200 * (S i : ℚ)
              + (Phi (i + 1) - Phi i)) := by
          apply Finset.sum_congr rfl
          intro i _
          push_cast
          ring
      _ = 25 * ∑ i ∈ Finset.range n, (A i : ℚ)
            - 1109 / 200 * ∑ i ∈ Finset.range n, (S i : ℚ)
            + (Phi n - Phi 0) := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
            ← Finset.mul_sum, ← Finset.mul_sum, htel]
  rw [hrewrite] at hsum
  linarith

/-- Finite ratio form: total A / total S <= 1109/5000 plus the
explicit Phi-range error.  The range bound `Phi u - Phi v <=
2749/100` is the table range [-19.75, 7.74], as an
explicit hypothesis. -/
theorem ratio_le {n : ℕ} {A S : ℕ → ℤ} {Phi : ℕ → ℚ}
    (hblock : ∀ i < n, (25 * A i - 6 * S i : ℚ) + 91 / 200 * S i
      + Phi (i + 1) - Phi i ≤ 0)
    (hrange : ∀ u v : ℕ, Phi u - Phi v ≤ 2749 / 100)
    (hSpos : 0 < ∑ i ∈ Finset.range n, (S i : ℚ)) :
    (∑ i ∈ Finset.range n, (A i : ℚ))
        / (∑ i ∈ Finset.range n, (S i : ℚ))
      ≤ 1109 / 5000
        + (2749 / 100)
          / (25 * ∑ i ∈ Finset.range n, (S i : ℚ)) := by
  have ht := telescope hblock
  have hr := hrange 0 n
  rw [div_le_iff₀ hSpos]
  have heq : (1109 / 5000
        + (2749 / 100)
          / (25 * ∑ i ∈ Finset.range n, (S i : ℚ)))
        * (∑ i ∈ Finset.range n, (S i : ℚ))
      = 1109 / 5000 * (∑ i ∈ Finset.range n, (S i : ℚ))
        + 2749 / 2500 := by
    have hT : (∑ i ∈ Finset.range n, (S i : ℚ)) ≠ 0 := ne_of_gt hSpos
    field_simp
    ring
  rw [heq]
  linarith [ht, hr]

/-- Gamma and route arithmetic: with A/S <= 1109/5000 and
log2(3) < 317/200 (explicit hypothesis form in the source),
Gamma = 1 / (1 - (A/S) * log2 3) <= 1000000/648447 < 1.54215
(NOT < 1.54214), and route = (1/2) / (1 + Gamma) >=
648447/3296894 > 0.19668 (not > 0.19669). -/
theorem gamma_route_arith :
    (1109 / 5000 : ℚ) * (317 / 200) = 351553 / 1000000
      ∧ (1 : ℚ) / (1 - 351553 / 1000000) = 1000000 / 648447
      ∧ (1000000 / 648447 : ℚ) < 154215 / 100000
      ∧ (1 / 2 : ℚ) / (1 + 1000000 / 648447) = 648447 / 3296894
      ∧ ¬ (1000000 / 648447 : ℚ) < 154214 / 100000
      ∧ (19668 / 100000 : ℚ) < 648447 / 3296894
      ∧ ¬ (19669 / 100000 : ℚ) < 648447 / 3296894 := by
  norm_num

/-- mu = 91/200 improves mu = 9/20 (mu450, SplitMu450 landed
abstract-conditional).  The finite check of n-2d85d372f6 itself
is a hypothesis of the source, not proved here. -/
theorem mu455_facts :
    (9 / 20 : ℚ) < 91 / 200
      ∧ (91 / 200 : ℚ) = 455 / 1000 := by
  norm_num

#print axioms telescope
#print axioms ratio_le
#print axioms gamma_route_arith
#print axioms mu455_facts

end SplitMu455
