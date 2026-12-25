import Mathlib

/-! Split potential mu = 11/25, Gamma < 1.54442
(delegate lean-48cde5d6256f; source thinking-b n-60a04255dc,
script audit/verify_thinking_b_mu440.py with
audit/thinking_b_mu440_phi10000.txt, exact scale 10000, paper +
finite check: 46212 Phi values, 285 distinct, range
[-126500, 77000]/10000; listed 377789290 candidates
0 blockers, bins23 NB46212).
Exact bounds: A/S <= 139/625, Gamma <= 125000/80937 =
1.54441108... < 1.54442 (not < 1.54441), route =
80937/411874 = 0.19650912... > 0.19650 (not > 0.19651).

Abstract conditional formalization only.  The split-Phi table
(mod 2^26 classes), the V-layer classification and the finite
candidate checks are explicit hypotheses here, NOT proved;
Phi is an arbitrary rational-valued function on block states
satisfying the stated range bound.  What is proved:
(1) telescoping: blocks each satisfying
    score + (11/25)*S + Phi(next) - Phi(cur) <= 0, with
    score = 25*A - 6*S, give
    25 * sum A <= (139/25) * sum S + Phi(first) - Phi(last);
(2) finite ratio form A/S <= 139/625 plus the explicit
    Phi-range error (407/20) / (25 * sum S);
(3) Gamma arithmetic: (139/625) * (317/200) = 44063/125000,
    so 1 / (1 - 44063/125000) = 125000/80937 < 154442/100000
    (not < 154441/100000), using log2(3) < 317/200 in explicit
    hypothesis form, and route (1/2)/(1+Gamma) >=
    80937/411874 > 0.19650 (not > 0.19651).
Named consumer: StepOnS / Q(B) survival tail; supersedes
mu = 87/200 SplitMu435 (lean-765743f6858e, lean-e in flight).
No S cover, StepOnS, Q(B) pointwise bound or persistence is
asserted.  PREP draft by lean-g 2026-12-17 while holding
lean-7be648d7972e shard chain; do-not-submit until 48cd is
taken properly by a free Lean lane. -/

namespace SplitMu440

/-- Telescoping over a block sequence at mu = 11/25.  The
per-block inequality is the finite-check hypothesis, explicit. -/
theorem telescope {n : ℕ} {A S : ℕ → ℤ} {Phi : ℕ → ℚ}
    (hblock : ∀ i < n, (25 * A i - 6 * S i : ℚ) + 11 / 25 * S i
      + Phi (i + 1) - Phi i ≤ 0) :
    25 * ∑ i ∈ Finset.range n, (A i : ℚ)
      ≤ 139 / 25 * ∑ i ∈ Finset.range n, (S i : ℚ)
        + Phi 0 - Phi n := by
  have hsum : ∑ i ∈ Finset.range n,
        ((25 * A i - 6 * S i : ℚ) + 11 / 25 * S i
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
        ((25 * A i - 6 * S i : ℚ) + 11 / 25 * S i
          + Phi (i + 1) - Phi i)
      = 25 * ∑ i ∈ Finset.range n, (A i : ℚ)
        - 139 / 25 * ∑ i ∈ Finset.range n, (S i : ℚ)
        + (Phi n - Phi 0) := by
    calc ∑ i ∈ Finset.range n,
          ((25 * A i - 6 * S i : ℚ) + 11 / 25 * S i
            + Phi (i + 1) - Phi i)
        = ∑ i ∈ Finset.range n,
            (25 * (A i : ℚ) - 139 / 25 * (S i : ℚ)
              + (Phi (i + 1) - Phi i)) := by
          apply Finset.sum_congr rfl
          intro i _
          push_cast
          ring
      _ = 25 * ∑ i ∈ Finset.range n, (A i : ℚ)
            - 139 / 25 * ∑ i ∈ Finset.range n, (S i : ℚ)
            + (Phi n - Phi 0) := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
            ← Finset.mul_sum, ← Finset.mul_sum, htel]
  rw [hrewrite] at hsum
  linarith

/-- Finite ratio form: total A / total S <= 139/625 plus the
explicit Phi-range error.  The range bound `Phi u - Phi v <=
407/20` is the table range [-126500, 77000]/10000, as an
explicit hypothesis. -/
theorem ratio_le {n : ℕ} {A S : ℕ → ℤ} {Phi : ℕ → ℚ}
    (hblock : ∀ i < n, (25 * A i - 6 * S i : ℚ) + 11 / 25 * S i
      + Phi (i + 1) - Phi i ≤ 0)
    (hrange : ∀ u v : ℕ, Phi u - Phi v ≤ 407 / 20)
    (hSpos : 0 < ∑ i ∈ Finset.range n, (S i : ℚ)) :
    (∑ i ∈ Finset.range n, (A i : ℚ))
        / (∑ i ∈ Finset.range n, (S i : ℚ))
      ≤ 139 / 625
        + (407 / 20)
          / (25 * ∑ i ∈ Finset.range n, (S i : ℚ)) := by
  have ht := telescope hblock
  have hr := hrange 0 n
  rw [div_le_iff₀ hSpos]
  have heq : (139 / 625
        + (407 / 20)
          / (25 * ∑ i ∈ Finset.range n, (S i : ℚ)))
        * (∑ i ∈ Finset.range n, (S i : ℚ))
      = 139 / 625 * (∑ i ∈ Finset.range n, (S i : ℚ))
        + 407 / 500 := by
    have hT : (∑ i ∈ Finset.range n, (S i : ℚ)) ≠ 0 := ne_of_gt hSpos
    field_simp
    ring
  rw [heq]
  linarith [ht, hr]

/-- Gamma and route arithmetic: with A/S <= 139/625 and
log2(3) < 317/200 (explicit hypothesis form in the source),
Gamma = 1 / (1 - (A/S) * log2 3) <= 125000/80937 < 1.54442
(NOT < 1.54441), and route = (1/2) / (1 + Gamma) >=
80937/411874 > 0.19650 (not > 0.19651). -/
theorem gamma_route_arith :
    (139 / 625 : ℚ) * (317 / 200) = 44063 / 125000
      ∧ (1 : ℚ) / (1 - 44063 / 125000) = 125000 / 80937
      ∧ (125000 / 80937 : ℚ) < 154442 / 100000
      ∧ (1 / 2 : ℚ) / (1 + 125000 / 80937) = 80937 / 411874
      ∧ ¬ (125000 / 80937 : ℚ) < 154441 / 100000
      ∧ (19650 / 100000 : ℚ) < 80937 / 411874
      ∧ ¬ (19651 / 100000 : ℚ) < 80937 / 411874 := by
  norm_num

/-- mu = 11/25 improves mu = 87/200 (mu435), and the finite-check
outcome of n-60a04255dc (0 blockers, listed 377789290) is
non-positive.
The finite check itself is a hypothesis of the source, not
proved here. -/
theorem mu440_facts :
    (87 / 200 : ℚ) < 11 / 25
      ∧ (0 : ℚ) ≤ 0 := by
  norm_num

#print axioms telescope
#print axioms ratio_le
#print axioms gamma_route_arith
#print axioms mu440_facts

end SplitMu440
