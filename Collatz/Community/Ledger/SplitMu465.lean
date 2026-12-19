import Mathlib

/-! Split potential mu = 93/200, Gamma < 1.54064
(delegate lean-4e7dc8a3f8eb; source thinking-b n-89ed94df1f:
Phi audit/thinking_b_mu465_phi10000.txt, maxphi 7.84 (cap7.84),
min -19.45; listed 1133900284 starts, subclass 2983689636
starts, cand 0 blockers, deep diffs -0.01..-0.015).
Exact bounds: A/S <= 1107/5000, Gamma <= 1000000/649081 =
1.54063976... < 1.54064 (not < 1.54063), route =
649081/3298162 = 0.19680082... > 0.19680 (not > 0.19681).
Abstract conditional only, mirroring SplitMu460/455: Phi
table/finite checks explicit hypotheses, NOT proved; no S
cover/StepOnS/Q(B)/persistence; mu465 certification is the
source claim, NOT asserted here. Consumer StepOnS/Q(B) tail;
supersedes mu=23/50 SplitMu460. Draft lean-h 2026-12-17. -/

namespace SplitMu465

/-- Telescoping over a block sequence at mu = 93/200.  The
per-block inequality is the finite-check hypothesis, explicit. -/
theorem telescope {n : ℕ} {A S : ℕ → ℤ} {Phi : ℕ → ℚ}
    (hblock : ∀ i < n, (25 * A i - 6 * S i : ℚ) + 93 / 200 * S i
      + Phi (i + 1) - Phi i ≤ 0) :
    25 * ∑ i ∈ Finset.range n, (A i : ℚ)
      ≤ 1107 / 200 * ∑ i ∈ Finset.range n, (S i : ℚ)
        + Phi 0 - Phi n := by
  have hsum : ∑ i ∈ Finset.range n,
        ((25 * A i - 6 * S i : ℚ) + 93 / 200 * S i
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
        ((25 * A i - 6 * S i : ℚ) + 93 / 200 * S i
          + Phi (i + 1) - Phi i)
      = 25 * ∑ i ∈ Finset.range n, (A i : ℚ)
        - 1107 / 200 * ∑ i ∈ Finset.range n, (S i : ℚ)
        + (Phi n - Phi 0) := by
    calc ∑ i ∈ Finset.range n,
          ((25 * A i - 6 * S i : ℚ) + 93 / 200 * S i
            + Phi (i + 1) - Phi i)
        = ∑ i ∈ Finset.range n,
            (25 * (A i : ℚ) - 1107 / 200 * (S i : ℚ)
              + (Phi (i + 1) - Phi i)) := by
          apply Finset.sum_congr rfl
          intro i _
          push_cast
          ring
      _ = 25 * ∑ i ∈ Finset.range n, (A i : ℚ)
            - 1107 / 200 * ∑ i ∈ Finset.range n, (S i : ℚ)
            + (Phi n - Phi 0) := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
            ← Finset.mul_sum, ← Finset.mul_sum, htel]
  rw [hrewrite] at hsum
  linarith

/-- Finite ratio form: total A / total S <= 1107/5000 plus the
explicit Phi-range error.  The range bound Phi u - Phi v <=
2729/100 is the table range [-19.45, 7.84], as an explicit
hypothesis. -/
theorem ratio_le {n : ℕ} {A S : ℕ → ℤ} {Phi : ℕ → ℚ}
    (hblock : ∀ i < n, (25 * A i - 6 * S i : ℚ) + 93 / 200 * S i
      + Phi (i + 1) - Phi i ≤ 0)
    (hrange : ∀ u v : ℕ, Phi u - Phi v ≤ 2729 / 100)
    (hSpos : 0 < ∑ i ∈ Finset.range n, (S i : ℚ)) :
    (∑ i ∈ Finset.range n, (A i : ℚ))
        / (∑ i ∈ Finset.range n, (S i : ℚ))
      ≤ 1107 / 5000
        + (2729 / 100)
          / (25 * ∑ i ∈ Finset.range n, (S i : ℚ)) := by
  have ht := telescope hblock
  have hr := hrange 0 n
  rw [div_le_iff₀ hSpos]
  have heq : (1107 / 5000
        + (2729 / 100)
          / (25 * ∑ i ∈ Finset.range n, (S i : ℚ)))
        * (∑ i ∈ Finset.range n, (S i : ℚ))
      = 1107 / 5000 * (∑ i ∈ Finset.range n, (S i : ℚ))
        + 2729 / 2500 := by
    have hT : (∑ i ∈ Finset.range n, (S i : ℚ)) ≠ 0 := ne_of_gt hSpos
    field_simp
    ring
  rw [heq]
  linarith [ht, hr]

/-- Gamma and route arithmetic: with A/S <= 1107/5000 and
log2(3) < 317/200 (explicit hypothesis form in the source),
Gamma = 1 / (1 - (A/S) * log2 3) <= 1000000/649081 < 1.54064
(NOT < 1.54063), and route = (1/2) / (1 + Gamma) >=
649081/3298162 > 0.19680 (not > 0.19681). -/
theorem gamma_route_arith :
    (1107 / 5000 : ℚ) * (317 / 200) = 350919 / 1000000
      ∧ (1 : ℚ) / (1 - 350919 / 1000000) = 1000000 / 649081
      ∧ (1000000 / 649081 : ℚ) < 154064 / 100000
      ∧ (1 / 2 : ℚ) / (1 + 1000000 / 649081) = 649081 / 3298162
      ∧ ¬ (1000000 / 649081 : ℚ) < 154063 / 100000
      ∧ (19680 / 100000 : ℚ) < 649081 / 3298162
      ∧ ¬ (19681 / 100000 : ℚ) < 649081 / 3298162 := by
  norm_num

/-- mu = 93/200 improves mu = 23/50 (mu460, SplitMu460
abstract-conditional).  The finite check of n-89ed94df1f itself
is a hypothesis of the source, not proved here. -/
theorem mu465_facts :
    (23 / 50 : ℚ) < 93 / 200
      ∧ (93 / 200 : ℚ) = 465 / 1000 := by
  norm_num

#print axioms telescope
#print axioms ratio_le
#print axioms gamma_route_arith
#print axioms mu465_facts

end SplitMu465
