import Mathlib

/-! Split potential mu = 17/40, Gamma < 1.54669
(delegate lean-302f7177df97; source thinking-b n-bfe0af5e76,
script audit/verify_thinking_b_mu425.py with
audit/thinking_b_mu425_phi10000.txt, exact scale 10000, paper +
finite check: 46061 Phi values, 171 distinct, range
[-126500, 77000]/10000; 376982916 listed candidates worst
-0.095; 155602114 subclass candidates worst -0.005).
Exact bounds: A/S <= 223/1000, Gamma <= 200000/129309 =
1.54668275... < 1.54669 (not < 1.54668), route =
129309/658618 = 0.19633383... > 0.19633 (not > 0.19634).

Abstract conditional formalization only.  The split-Phi table
(mod 2^26 classes), the V-layer classification and the finite
candidate checks are explicit hypotheses here, NOT proved;
Phi is an arbitrary rational-valued function on block states
satisfying the stated range bound.  What is proved:
(1) telescoping: blocks each satisfying
    score + (17/40)*S + Phi(next) - Phi(cur) <= 0, with
    score = 25*A - 6*S, give
    25 * sum A <= (223/40) * sum S + Phi(first) - Phi(last);
(2) finite ratio form A/S <= 223/1000 plus the explicit
    Phi-range error (407/20) / (25 * sum S);
(3) Gamma arithmetic: (223/1000) * (317/200) = 70691/200000,
    so 1 / (1 - 70691/200000) = 200000/129309 < 154669/100000
    (not < 154668/100000), using log2(3) < 317/200 in explicit
    hypothesis form, and route (1/2)/(1+Gamma) >=
    129309/658618 > 0.19633 (not > 0.19634).
Named consumer: StepOnS / Q(B) survival tail; supersedes
mu = 21/50 SplitMu420 (landed lean-405e84a16600).
No S cover, StepOnS, Q(B) pointwise bound or persistence is
asserted.  PREP draft by lean-e 2026-12-17, do-not-submit
until 302f is taken properly by a free Lean lane. -/

namespace SplitMu425

/-- Telescoping over a block sequence at mu = 17/40.  The
per-block inequality is the finite-check hypothesis, explicit. -/
theorem telescope {n : ℕ} {A S : ℕ → ℤ} {Phi : ℕ → ℚ}
    (hblock : ∀ i < n, (25 * A i - 6 * S i : ℚ) + 17 / 40 * S i
      + Phi (i + 1) - Phi i ≤ 0) :
    25 * ∑ i ∈ Finset.range n, (A i : ℚ)
      ≤ 223 / 40 * ∑ i ∈ Finset.range n, (S i : ℚ)
        + Phi 0 - Phi n := by
  have hsum : ∑ i ∈ Finset.range n,
        ((25 * A i - 6 * S i : ℚ) + 17 / 40 * S i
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
        ((25 * A i - 6 * S i : ℚ) + 17 / 40 * S i
          + Phi (i + 1) - Phi i)
      = 25 * ∑ i ∈ Finset.range n, (A i : ℚ)
        - 223 / 40 * ∑ i ∈ Finset.range n, (S i : ℚ)
        + (Phi n - Phi 0) := by
    calc ∑ i ∈ Finset.range n,
          ((25 * A i - 6 * S i : ℚ) + 17 / 40 * S i
            + Phi (i + 1) - Phi i)
        = ∑ i ∈ Finset.range n,
            (25 * (A i : ℚ) - 223 / 40 * (S i : ℚ)
              + (Phi (i + 1) - Phi i)) := by
          apply Finset.sum_congr rfl
          intro i _
          push_cast
          ring
      _ = 25 * ∑ i ∈ Finset.range n, (A i : ℚ)
            - 223 / 40 * ∑ i ∈ Finset.range n, (S i : ℚ)
            + (Phi n - Phi 0) := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
            ← Finset.mul_sum, ← Finset.mul_sum, htel]
  rw [hrewrite] at hsum
  linarith

/-- Finite ratio form: total A / total S <= 223/1000 plus the
explicit Phi-range error.  The range bound `Phi u - Phi v <=
407/20` is the table range [-126500, 77000]/10000, as an
explicit hypothesis. -/
theorem ratio_le {n : ℕ} {A S : ℕ → ℤ} {Phi : ℕ → ℚ}
    (hblock : ∀ i < n, (25 * A i - 6 * S i : ℚ) + 17 / 40 * S i
      + Phi (i + 1) - Phi i ≤ 0)
    (hrange : ∀ u v : ℕ, Phi u - Phi v ≤ 407 / 20)
    (hSpos : 0 < ∑ i ∈ Finset.range n, (S i : ℚ)) :
    (∑ i ∈ Finset.range n, (A i : ℚ))
        / (∑ i ∈ Finset.range n, (S i : ℚ))
      ≤ 223 / 1000
        + (407 / 20)
          / (25 * ∑ i ∈ Finset.range n, (S i : ℚ)) := by
  have ht := telescope hblock
  have hr := hrange 0 n
  rw [div_le_iff₀ hSpos]
  have heq : (223 / 1000
        + (407 / 20)
          / (25 * ∑ i ∈ Finset.range n, (S i : ℚ)))
        * (∑ i ∈ Finset.range n, (S i : ℚ))
      = 223 / 1000 * (∑ i ∈ Finset.range n, (S i : ℚ))
        + 407 / 500 := by
    have hT : (∑ i ∈ Finset.range n, (S i : ℚ)) ≠ 0 := ne_of_gt hSpos
    field_simp
    ring
  rw [heq]
  linarith [ht, hr]

/-- Gamma and route arithmetic: with A/S <= 223/1000 and
log2(3) < 317/200 (explicit hypothesis form in the source),
Gamma = 1 / (1 - (A/S) * log2 3) <= 200000/129309 < 1.54669
(NOT < 1.54668), and route = (1/2) / (1 + Gamma) >=
129309/658618 > 0.19633 (not > 0.19634). -/
theorem gamma_route_arith :
    (223 / 1000 : ℚ) * (317 / 200) = 70691 / 200000
      ∧ (1 : ℚ) / (1 - 70691 / 200000) = 200000 / 129309
      ∧ (200000 / 129309 : ℚ) < 154669 / 100000
      ∧ (1 / 2 : ℚ) / (1 + 200000 / 129309) = 129309 / 658618
      ∧ ¬ (200000 / 129309 : ℚ) < 154668 / 100000
      ∧ (19633 / 100000 : ℚ) < 129309 / 658618
      ∧ ¬ (19634 / 100000 : ℚ) < 129309 / 658618 := by
  norm_num

/-- mu = 17/40 improves mu = 21/50 (mu420), and the finite-check
margins of n-bfe0af5e76 (worst -0.095 on listed candidates,
-0.005 on the subclass) are strict.  The margins themselves
are hypotheses of the source finite check, not proved here. -/
theorem mu425_facts :
    (21 / 50 : ℚ) < 17 / 40
      ∧ (-95 / 1000 : ℚ) < 0 ∧ (-5 / 1000 : ℚ) < 0 := by
  norm_num

#print axioms telescope
#print axioms ratio_le
#print axioms gamma_route_arith
#print axioms mu425_facts

end SplitMu425
