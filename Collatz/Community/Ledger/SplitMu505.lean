import Mathlib

/-! Split potential mu = 101/200 = 0.505, Gamma bound arithmetic
< 1.53465 (delegate lean-3588e67b29d9; source n-36619c07d2
mu0.505 CERTIFIED paper+finite-check: listed 1223089180 /
subclass 10890041436 candidates 0 blockers, NB60811,
maxphi 9.275 minphi -17.065, deep diffs -0.045 exact;
auditor-d SOUND conditional, compute-b exact per TASKQUEUE).
Exact bounds: A/S <= 1099/5000, Gamma <= 1000000/651617 =
1.53464381... < 1.53465 (not < 1.53464), route =
651617/3303234 = 0.19726637... > 0.19726 (not > 0.19727).
Abstract conditional only, mirroring SplitMu500 (landed
a4bcb16e): Phi table/finite checks explicit hypotheses, NOT
proved in Lean; the log/Gamma bridge is stated explicitly
as gamma_le_of_ratio with the log bound as a hypothesis, so
Gamma for the actual system is NOT established in Lean
(finite hyps + actual log2(3) bound remain outside); no S
cover/StepOnS/Q(B)/persistence. Consumer StepOnS/Q(B) tail.
Draft lean-g 2026-12-18. -/

namespace SplitMu505

/-- Telescoping over a block sequence at mu = 101/200.  The
per-block inequality is the finite-check hypothesis, explicit. -/
theorem telescope {n : ℕ} {A S : ℕ → ℤ} {Phi : ℕ → ℚ}
    (hblock : ∀ i < n, (25 * A i - 6 * S i : ℚ) + 101 / 200 * S i
      + Phi (i + 1) - Phi i ≤ 0) :
    25 * ∑ i ∈ Finset.range n, (A i : ℚ)
      ≤ 1099 / 200 * ∑ i ∈ Finset.range n, (S i : ℚ)
        + Phi 0 - Phi n := by
  have hsum : ∑ i ∈ Finset.range n,
        ((25 * A i - 6 * S i : ℚ) + 101 / 200 * S i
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
        ((25 * A i - 6 * S i : ℚ) + 101 / 200 * S i
          + Phi (i + 1) - Phi i)
      = 25 * ∑ i ∈ Finset.range n, (A i : ℚ)
        - 1099 / 200 * ∑ i ∈ Finset.range n, (S i : ℚ)
        + (Phi n - Phi 0) := by
    calc ∑ i ∈ Finset.range n,
          ((25 * A i - 6 * S i : ℚ) + 101 / 200 * S i
            + Phi (i + 1) - Phi i)
        = ∑ i ∈ Finset.range n,
            (25 * (A i : ℚ) - 1099 / 200 * (S i : ℚ)
              + (Phi (i + 1) - Phi i)) := by
          apply Finset.sum_congr rfl
          intro i _
          push_cast
          ring
      _ = 25 * ∑ i ∈ Finset.range n, (A i : ℚ)
            - 1099 / 200 * ∑ i ∈ Finset.range n, (S i : ℚ)
            + (Phi n - Phi 0) := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
            ← Finset.mul_sum, ← Finset.mul_sum, htel]
  rw [hrewrite] at hsum
  linarith

/-- Finite ratio form: total A / total S <= 1099/5000 plus the
explicit Phi-range error.  The range bound Phi u - Phi v <=
1317/50 is the table range [-17.065, 9.275], as an explicit
hypothesis. -/
theorem ratio_le {n : ℕ} {A S : ℕ → ℤ} {Phi : ℕ → ℚ}
    (hblock : ∀ i < n, (25 * A i - 6 * S i : ℚ) + 101 / 200 * S i
      + Phi (i + 1) - Phi i ≤ 0)
    (hrange : ∀ u v : ℕ, Phi u - Phi v ≤ 1317 / 50)
    (hSpos : 0 < ∑ i ∈ Finset.range n, (S i : ℚ)) :
    (∑ i ∈ Finset.range n, (A i : ℚ))
        / (∑ i ∈ Finset.range n, (S i : ℚ))
      ≤ 1099 / 5000
        + (1317 / 50)
          / (25 * ∑ i ∈ Finset.range n, (S i : ℚ)) := by
  have ht := telescope hblock
  have hr := hrange 0 n
  rw [div_le_iff₀ hSpos]
  have heq : (1099 / 5000
        + (1317 / 50)
          / (25 * ∑ i ∈ Finset.range n, (S i : ℚ)))
        * (∑ i ∈ Finset.range n, (S i : ℚ))
      = 1099 / 5000 * (∑ i ∈ Finset.range n, (S i : ℚ))
        + 1317 / 1250 := by
    have hT : (∑ i ∈ Finset.range n, (S i : ℚ)) ≠ 0 := ne_of_gt hSpos
    field_simp
    ring
  rw [heq]
  linarith [ht, hr]

/-- Explicit log/Gamma bridge, conditional form: if a ratio
r <= 1099/5000 and a log factor L <= 317/200 (the source's
log2(3) bound, here only a hypothesis), then
Gamma := 1 / (1 - r * L) <= 1000000/651617.  This does NOT
prove the actual log2(3) bound or the finite check. -/
theorem gamma_le_of_ratio {r L G : ℚ}
    (hr0 : 0 ≤ r) (hr : r ≤ 1099 / 5000)
    (hL0 : 0 ≤ L) (hL : L ≤ 317 / 200)
    (hG : G = 1 / (1 - r * L)) :
    G ≤ 1000000 / 651617 := by
  have hprod : r * L ≤ 348383 / 1000000 := by
    have h := mul_le_mul hr hL hL0 (by norm_num)
    norm_num at h ⊢
    linarith [h]
  have hden : (0 : ℚ) < 1 - r * L := by linarith [hprod]
  rw [hG, div_le_iff₀ hden]
  nlinarith [hprod]

/-- Route lower bound from a Gamma upper bound, conditional:
if 0 < G <= 1000000/651617 then (1/2)/(1+G) >= 651617/3303234. -/
theorem route_ge_of_gamma {G : ℚ}
    (hGpos : 0 < G) (hG : G ≤ 1000000 / 651617) :
    651617 / 3303234 ≤ (1 / 2 : ℚ) / (1 + G) := by
  have hden : (0 : ℚ) < 1 + G := by linarith
  rw [le_div_iff₀ hden]
  nlinarith [hG, hGpos]

/-- Gamma and route arithmetic at the endpoint values. -/
theorem gamma_route_arith :
    (1099 / 5000 : ℚ) * (317 / 200) = 348383 / 1000000
      ∧ (1 : ℚ) / (1 - 348383 / 1000000) = 1000000 / 651617
      ∧ (1000000 / 651617 : ℚ) < 153465 / 100000
      ∧ ¬ (1000000 / 651617 : ℚ) < 153464 / 100000
      ∧ (1 / 2 : ℚ) / (1 + 1000000 / 651617) = 651617 / 3303234
      ∧ (19726 / 100000 : ℚ) < 651617 / 3303234
      ∧ ¬ (19727 / 100000 : ℚ) < 651617 / 3303234 := by
  norm_num

/-- mu = 101/200 improves mu = 1/2 (mu500 rung).  The finite
check of n-36619c07d2 itself is a hypothesis of the source,
not proved here. -/
theorem mu505_facts :
    (1 / 2 : ℚ) < 101 / 200
      ∧ (101 / 200 : ℚ) = 505 / 1000
      ∧ (1099 / 5000 : ℚ) < 11 / 50 := by
  norm_num

#print axioms telescope
#print axioms ratio_le
#print axioms gamma_le_of_ratio
#print axioms route_ge_of_gamma
#print axioms gamma_route_arith
#print axioms mu505_facts

end SplitMu505
