import Mathlib

/-! Split potential mu = 23/50, Gamma < 1.54140
(delegate lean-f79666251fa7; source thinking-b n-469c460092:
Phi audit/thinking_b_mu460_phi10000.txt, 46295 values x10000,
maxphi 7.74, min -19.67, bins NB46295; listed 1121101200 starts,
subclass 4269051748 starts, cand 0 blockers, deep diffs -0.01).
Exact bounds: A/S <= 277/1250, Gamma <= 250000/162191 =
1.54139255... < 1.54140 (not < 1.54139), route =
162191/824382 = 0.19674252... > 0.19674 (not > 0.19675).
Abstract conditional only, mirroring landed SplitMu455: Phi
table/finite checks explicit hypotheses, NOT proved; no S
cover/StepOnS/Q(B)/persistence; mu460 certification is the
source claim, NOT asserted here. Consumer StepOnS/Q(B) tail;
supersedes mu=91/200 SplitMu455. Draft lean-b 2026-12-17. -/

namespace SplitMu460

/-- Telescoping over a block sequence at mu = 23/50.  The
per-block inequality is the finite-check hypothesis, explicit. -/
theorem telescope {n : ℕ} {A S : ℕ → ℤ} {Phi : ℕ → ℚ}
    (hblock : ∀ i < n, (25 * A i - 6 * S i : ℚ) + 23 / 50 * S i
      + Phi (i + 1) - Phi i ≤ 0) :
    25 * ∑ i ∈ Finset.range n, (A i : ℚ)
      ≤ 277 / 50 * ∑ i ∈ Finset.range n, (S i : ℚ)
        + Phi 0 - Phi n := by
  have hsum : ∑ i ∈ Finset.range n,
        ((25 * A i - 6 * S i : ℚ) + 23 / 50 * S i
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
        ((25 * A i - 6 * S i : ℚ) + 23 / 50 * S i
          + Phi (i + 1) - Phi i)
      = 25 * ∑ i ∈ Finset.range n, (A i : ℚ)
        - 277 / 50 * ∑ i ∈ Finset.range n, (S i : ℚ)
        + (Phi n - Phi 0) := by
    calc ∑ i ∈ Finset.range n,
          ((25 * A i - 6 * S i : ℚ) + 23 / 50 * S i
            + Phi (i + 1) - Phi i)
        = ∑ i ∈ Finset.range n,
            (25 * (A i : ℚ) - 277 / 50 * (S i : ℚ)
              + (Phi (i + 1) - Phi i)) := by
          apply Finset.sum_congr rfl
          intro i _
          push_cast
          ring
      _ = 25 * ∑ i ∈ Finset.range n, (A i : ℚ)
            - 277 / 50 * ∑ i ∈ Finset.range n, (S i : ℚ)
            + (Phi n - Phi 0) := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
            ← Finset.mul_sum, ← Finset.mul_sum, htel]
  rw [hrewrite] at hsum
  linarith

/-- Finite ratio form: total A / total S <= 277/1250 plus the
explicit Phi-range error.  The range bound `Phi u - Phi v <=
2741/100` is the table range [-19.67, 7.74], as an
explicit hypothesis. -/
theorem ratio_le {n : ℕ} {A S : ℕ → ℤ} {Phi : ℕ → ℚ}
    (hblock : ∀ i < n, (25 * A i - 6 * S i : ℚ) + 23 / 50 * S i
      + Phi (i + 1) - Phi i ≤ 0)
    (hrange : ∀ u v : ℕ, Phi u - Phi v ≤ 2741 / 100)
    (hSpos : 0 < ∑ i ∈ Finset.range n, (S i : ℚ)) :
    (∑ i ∈ Finset.range n, (A i : ℚ))
        / (∑ i ∈ Finset.range n, (S i : ℚ))
      ≤ 277 / 1250
        + (2741 / 100)
          / (25 * ∑ i ∈ Finset.range n, (S i : ℚ)) := by
  have ht := telescope hblock
  have hr := hrange 0 n
  rw [div_le_iff₀ hSpos]
  have heq : (277 / 1250
        + (2741 / 100)
          / (25 * ∑ i ∈ Finset.range n, (S i : ℚ)))
        * (∑ i ∈ Finset.range n, (S i : ℚ))
      = 277 / 1250 * (∑ i ∈ Finset.range n, (S i : ℚ))
        + 2741 / 2500 := by
    have hT : (∑ i ∈ Finset.range n, (S i : ℚ)) ≠ 0 := ne_of_gt hSpos
    field_simp
    ring
  rw [heq]
  linarith [ht, hr]

/-- Gamma and route arithmetic: with A/S <= 277/1250 and
log2(3) < 317/200 (explicit hypothesis form in the source),
Gamma = 1 / (1 - (A/S) * log2 3) <= 250000/162191 < 1.54140
(NOT < 1.54139), and route = (1/2) / (1 + Gamma) >=
162191/824382 > 0.19674 (not > 0.19675). -/
theorem gamma_route_arith :
    (277 / 1250 : ℚ) * (317 / 200) = 87809 / 250000
      ∧ (1 : ℚ) / (1 - 87809 / 250000) = 250000 / 162191
      ∧ (250000 / 162191 : ℚ) < 154140 / 100000
      ∧ (1 / 2 : ℚ) / (1 + 250000 / 162191) = 162191 / 824382
      ∧ ¬ (250000 / 162191 : ℚ) < 154139 / 100000
      ∧ (19674 / 100000 : ℚ) < 162191 / 824382
      ∧ ¬ (19675 / 100000 : ℚ) < 162191 / 824382 := by
  norm_num

/-- mu = 23/50 improves mu = 91/200 (mu455, SplitMu455 landed
abstract-conditional).  The finite check of n-469c460092 itself
is a hypothesis of the source, not proved here. -/
theorem mu460_facts :
    (91 / 200 : ℚ) < 23 / 50
      ∧ (23 / 50 : ℚ) = 460 / 1000 := by
  norm_num

#print axioms telescope
#print axioms ratio_le
#print axioms gamma_route_arith
#print axioms mu460_facts

end SplitMu460
