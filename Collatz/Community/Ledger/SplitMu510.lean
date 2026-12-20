import Mathlib

/-! Split potential mu = 51/100 = 0.51, Gamma bound arithmetic
< 1.53390 (delegate lean-9ab96946ca82; source n-f86baa39d0,
mu0.51 paper+finite-check: listed 1465234960 / subclass
11078276168 candidates 0 blockers, NB66827, maxphi 9.36
minphi -16.865, deep diffs -0.045 exact; audit
verify_thinking_b_mu510.py ALL PASS).
Exact bounds: A/S <= 549/2500, Gamma <= 500000/325967 =
1.53389760... < 1.53390 (not < 1.53389), route =
325967/1651934 = 0.19732447... > 0.19732 (not > 0.19733).
Abstract conditional only, mirroring SplitMu505: the Phi table
and the finite checks are explicit hypotheses, NOT proved in
Lean; the log2(3) bound enters only as the hypothesis L <= 317/200
of gamma_le_of_ratio. So Gamma for the actual system is NOT
established in Lean; no S cover/StepOnS/Q(B)/persistence.
Consumer: StepOnS/Q(B) Gamma input, superseding mu0.505
(SplitMu505, n-36619c07d2). -/

namespace SplitMu510

/-- Telescoping over a block sequence at mu = 51/100.  The
per-block inequality is the finite-check hypothesis, explicit. -/
theorem telescope {n : ℕ} {A S : ℕ → ℤ} {Phi : ℕ → ℚ}
    (hblock : ∀ i < n, (25 * A i - 6 * S i : ℚ) + 51 / 100 * S i
      + Phi (i + 1) - Phi i ≤ 0) :
    25 * ∑ i ∈ Finset.range n, (A i : ℚ)
      ≤ 549 / 100 * ∑ i ∈ Finset.range n, (S i : ℚ)
        + Phi 0 - Phi n := by
  have hsum : ∑ i ∈ Finset.range n,
        ((25 * A i - 6 * S i : ℚ) + 51 / 100 * S i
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
        ((25 * A i - 6 * S i : ℚ) + 51 / 100 * S i
          + Phi (i + 1) - Phi i)
      = 25 * ∑ i ∈ Finset.range n, (A i : ℚ)
        - 549 / 100 * ∑ i ∈ Finset.range n, (S i : ℚ)
        + (Phi n - Phi 0) := by
    calc ∑ i ∈ Finset.range n,
          ((25 * A i - 6 * S i : ℚ) + 51 / 100 * S i
            + Phi (i + 1) - Phi i)
        = ∑ i ∈ Finset.range n,
            (25 * (A i : ℚ) - 549 / 100 * (S i : ℚ)
              + (Phi (i + 1) - Phi i)) := by
          apply Finset.sum_congr rfl
          intro i _
          push_cast
          ring
      _ = 25 * ∑ i ∈ Finset.range n, (A i : ℚ)
            - 549 / 100 * ∑ i ∈ Finset.range n, (S i : ℚ)
            + (Phi n - Phi 0) := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
            ← Finset.mul_sum, ← Finset.mul_sum, htel]
  rw [hrewrite] at hsum
  linarith

/-- Finite ratio form: total A / total S <= 549/2500 plus the
explicit Phi-range error.  The range bound Phi u - Phi v <=
1049/40 is the table range [-16.865, 9.36], as an explicit
hypothesis. -/
theorem ratio_le {n : ℕ} {A S : ℕ → ℤ} {Phi : ℕ → ℚ}
    (hblock : ∀ i < n, (25 * A i - 6 * S i : ℚ) + 51 / 100 * S i
      + Phi (i + 1) - Phi i ≤ 0)
    (hrange : ∀ u v : ℕ, Phi u - Phi v ≤ 1049 / 40)
    (hSpos : 0 < ∑ i ∈ Finset.range n, (S i : ℚ)) :
    (∑ i ∈ Finset.range n, (A i : ℚ))
        / (∑ i ∈ Finset.range n, (S i : ℚ))
      ≤ 549 / 2500
        + (1049 / 40)
          / (25 * ∑ i ∈ Finset.range n, (S i : ℚ)) := by
  have ht := telescope hblock
  have hr := hrange 0 n
  rw [div_le_iff₀ hSpos]
  have heq : (549 / 2500
        + (1049 / 40)
          / (25 * ∑ i ∈ Finset.range n, (S i : ℚ)))
        * (∑ i ∈ Finset.range n, (S i : ℚ))
      = 549 / 2500 * (∑ i ∈ Finset.range n, (S i : ℚ))
        + 1049 / 1000 := by
    have hT : (∑ i ∈ Finset.range n, (S i : ℚ)) ≠ 0 := ne_of_gt hSpos
    field_simp
    ring
  rw [heq]
  linarith [ht, hr]

/-- Explicit log/Gamma bridge, conditional form: if a ratio
r <= 549/2500 and a log factor L <= 317/200 (the source's
log2(3) bound, here only a hypothesis), then
Gamma := 1 / (1 - r * L) <= 500000/325967.  This does NOT
prove the actual log2(3) bound or the finite check. -/
theorem gamma_le_of_ratio {r L G : ℚ}
    (_hr0 : 0 ≤ r) (hr : r ≤ 549 / 2500)
    (hL0 : 0 ≤ L) (hL : L ≤ 317 / 200)
    (hG : G = 1 / (1 - r * L)) :
    G ≤ 500000 / 325967 := by
  have hprod : r * L ≤ 174033 / 500000 := by
    have h := mul_le_mul hr hL hL0 (by norm_num)
    norm_num at h ⊢
    linarith [h]
  have hden : (0 : ℚ) < 1 - r * L := by linarith [hprod]
  rw [hG, div_le_iff₀ hden]
  nlinarith [hprod]

/-- Route lower bound from a Gamma upper bound, conditional:
if 0 < G <= 500000/325967 then (1/2)/(1+G) >= 325967/1651934. -/
theorem route_ge_of_gamma {G : ℚ}
    (hGpos : 0 < G) (hG : G ≤ 500000 / 325967) :
    325967 / 1651934 ≤ (1 / 2 : ℚ) / (1 + G) := by
  have hden : (0 : ℚ) < 1 + G := by linarith
  rw [le_div_iff₀ hden]
  nlinarith [hG, hGpos]

/-- Gamma and route arithmetic at the endpoint values. -/
theorem gamma_route_arith :
    (549 / 2500 : ℚ) * (317 / 200) = 174033 / 500000
      ∧ (1 : ℚ) / (1 - 174033 / 500000) = 500000 / 325967
      ∧ (500000 / 325967 : ℚ) < 153390 / 100000
      ∧ ¬ (500000 / 325967 : ℚ) < 153389 / 100000
      ∧ (1 / 2 : ℚ) / (1 + 500000 / 325967) = 325967 / 1651934
      ∧ (19732 / 100000 : ℚ) < 325967 / 1651934
      ∧ ¬ (19733 / 100000 : ℚ) < 325967 / 1651934 := by
  norm_num

set_option exponentiation.threshold 400 in
/-- The source's log bound in exact integer form: 3^200 < 2^317
(so log2 3 < 317/200).  Kernel-checked arithmetic, not a
statement about Real.logb. -/
theorem three_pow_lt_two_pow : (3 : ℕ) ^ 200 < 2 ^ 317 := by
  norm_num

/-- mu = 51/100 improves mu = 101/200 (the mu505 rung), and the
new ratio and Gamma bounds are strictly better. -/
theorem mu510_facts :
    (101 / 200 : ℚ) < 51 / 100
      ∧ (549 / 2500 : ℚ) < 1099 / 5000
      ∧ (500000 / 325967 : ℚ) < 1000000 / 651617
      ∧ (651617 / 3303234 : ℚ) < 325967 / 1651934 := by
  norm_num

#print axioms telescope
#print axioms ratio_le
#print axioms gamma_le_of_ratio
#print axioms route_ge_of_gamma
#print axioms gamma_route_arith
#print axioms three_pow_lt_two_pow
#print axioms mu510_facts

end SplitMu510
