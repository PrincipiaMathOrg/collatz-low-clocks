import Mathlib
import Collatz.Community.Ledger.PhiP4Reduction
import Collatz.Community.Ledger.PhiP4Samples

/-! Pair-expansion bridge for the Phi P4 reduction (part
lean-e20611497402, source note n-a2ae299392), instantiating the landed
PhiP4Reduction.PhiRecursion structure and PhiP4Samples bridges.

Explicit-hypothesis assembly only: the concrete identification
Phi_k(beta) = inc_k(-log_2 beta), the sample-class derivation, and the
bounds Q_k <= 23/20, a_2 <= 1/4, a_5 <= 11/20, a_0 <= 21/50 are NOT
proved here. What is proved: the two/three/four-step pair expansion of
Phi_{k+1}(beta) for every residue beta mod 9 in {1,2,4,5,7,8}
(the residues with a recursion step; beta = 4 via
PhiP4Samples.beta4_pair_expansion; beta = 1, 2, 8, 5, 7 here), each
expressing Phi_{k+1}(beta) through Phi_{k+1} at a multiple of beta and
one Phi_k carry term, and the sample-sum to (CANCEL) consumer assembly
composing PhiP4Samples.sample_sums_le with
PhiP4Reduction.cancel_of_p4_le. -/

namespace PhiP4PairBridge

open PhiP4Reduction

/-- Beta = 4 (mod 9) pair expansion, instantiated from the landed
PhiRecursion structure (bridge to PhiP4Samples.beta4_pair_expansion,
which takes the plain/carry hypotheses separately). -/
theorem beta4_pair_expansion_of_recursion {Phi : ℕ → ℤ → ℝ} {k : ℕ}
    {β : ℤ} (hβ : β % 9 = 4) (h : PhiRecursion Phi) :
    Phi (k + 1) β = (9 / 16 : ℝ) * Phi (k + 1) (4 * β)
      + (9 / 16 : ℝ) * Phi k ((4 * β - 1) / 3) :=
  PhiP4Samples.beta4_pair_expansion hβ h.step_plain h.step_carry

/-- Beta = 1 (mod 9): plain step at beta, then carry step at 2 beta
(residue 2), giving the same 9/16 + 9/16 pair form as beta = 4. -/
theorem beta1_pair_expansion {Phi : ℕ → ℤ → ℝ} {k : ℕ} {β : ℤ}
    (hβ : β % 9 = 1) (h : PhiRecursion Phi) :
    Phi (k + 1) β = (9 / 16 : ℝ) * Phi (k + 1) (4 * β)
      + (9 / 16 : ℝ) * Phi k ((4 * β - 1) / 3) := by
  have h2β : (2 * β) % 9 = 2 := by omega
  have step1 := h.step_plain (k + 1) β (Or.inl hβ)
  have step2 := h.step_carry k (2 * β) (Or.inl h2β)
  have harg : (2 * (2 * β) - 1) / 3 = (4 * β - 1) / 3 := by congr 1; ring
  have e : 2 * (2 * β) = 4 * β := by ring
  rw [step1, step2, harg, e]
  ring

/-- Beta = 2 (mod 9): carry step at beta, then plain step at 2 beta
(residue 4) at level k + 1. -/
theorem beta2_pair_expansion {Phi : ℕ → ℤ → ℝ} {k : ℕ} {β : ℤ}
    (hβ : β % 9 = 2) (h : PhiRecursion Phi) :
    Phi (k + 1) β = (9 / 16 : ℝ) * Phi (k + 1) (4 * β)
      + (3 / 4 : ℝ) * Phi k ((2 * β - 1) / 3) := by
  have h2β : (2 * β) % 9 = 4 := by omega
  have step1 := h.step_carry k β (Or.inl hβ)
  have step2 := h.step_plain (k + 1) (2 * β)
    (Or.inr (Or.inl h2β))
  have e : 2 * (2 * β) = 4 * β := by ring
  rw [step1, step2, e]
  ring

/-- Beta = 8 (mod 9): carry step at beta, then plain step at 2 beta
(residue 7) at level k + 1; same coefficients as beta = 2. -/
theorem beta8_pair_expansion {Phi : ℕ → ℤ → ℝ} {k : ℕ} {β : ℤ}
    (hβ : β % 9 = 8) (h : PhiRecursion Phi) :
    Phi (k + 1) β = (9 / 16 : ℝ) * Phi (k + 1) (4 * β)
      + (3 / 4 : ℝ) * Phi k ((2 * β - 1) / 3) := by
  have h2β : (2 * β) % 9 = 7 := by omega
  have step1 := h.step_carry k β (Or.inr hβ)
  have step2 := h.step_plain (k + 1) (2 * β)
    (Or.inr (Or.inr (Or.inr h2β)))
  have e : 2 * (2 * β) = 4 * β := by ring
  rw [step1, step2, e]
  ring

/-- Beta = 5 (mod 9): plain steps at beta and 2 beta (residue 1),
then carry step at 4 beta (residue 2). -/
theorem beta5_pair_expansion {Phi : ℕ → ℤ → ℝ} {k : ℕ} {β : ℤ}
    (hβ : β % 9 = 5) (h : PhiRecursion Phi) :
    Phi (k + 1) β = (27 / 64 : ℝ) * Phi (k + 1) (8 * β)
      + (27 / 64 : ℝ) * Phi k ((8 * β - 1) / 3) := by
  have h2β : (2 * β) % 9 = 1 := by omega
  have h4β : (4 * β) % 9 = 2 := by omega
  have step1 := h.step_plain (k + 1) β
    (Or.inr (Or.inr (Or.inl hβ)))
  have step2 := h.step_plain (k + 1) (2 * β) (Or.inl h2β)
  have step3 := h.step_carry k (4 * β) (Or.inl h4β)
  have harg : (2 * (4 * β) - 1) / 3 = (8 * β - 1) / 3 := by congr 1; ring
  have e1 : 2 * (2 * β) = 4 * β := by ring
  have e2 : 2 * (4 * β) = 8 * β := by ring
  rw [step1, step2, e1, step3, harg, e2]
  ring

/-- Beta = 7 (mod 9): plain steps at beta, 2 beta (residue 5) and
4 beta (residue 1), then carry step at 8 beta (residue 2). -/
theorem beta7_pair_expansion {Phi : ℕ → ℤ → ℝ} {k : ℕ} {β : ℤ}
    (hβ : β % 9 = 7) (h : PhiRecursion Phi) :
    Phi (k + 1) β = (81 / 256 : ℝ) * Phi (k + 1) (16 * β)
      + (81 / 256 : ℝ) * Phi k ((16 * β - 1) / 3) := by
  have h2β : (2 * β) % 9 = 5 := by omega
  have h4β : (4 * β) % 9 = 1 := by omega
  have h8β : (8 * β) % 9 = 2 := by omega
  have step1 := h.step_plain (k + 1) β
    (Or.inr (Or.inr (Or.inr hβ)))
  have step2 := h.step_plain (k + 1) (2 * β)
    (Or.inr (Or.inr (Or.inl h2β)))
  have step3 := h.step_plain (k + 1) (4 * β) (Or.inl h4β)
  have step4 := h.step_carry k (8 * β) (Or.inl h8β)
  have harg : (2 * (8 * β) - 1) / 3 = (16 * β - 1) / 3 := by congr 1; ring
  have e1 : 2 * (2 * β) = 4 * β := by ring
  have e2 : 2 * (4 * β) = 8 * β := by ring
  have e3 : 2 * (8 * β) = 16 * β := by ring
  rw [step1, step2, e1, step3, e2, step4, harg, e3]
  ring

/-- Consumer assembly: the sample hypotheses of
PhiP4Samples.sample_sums_le give both sample sums <= 129/100, hence
each sum divided by (1 - (3/4)^12) is < 4/3 by
PhiP4Reduction.cancel_of_p4_le (the (CANCEL) form of
n-a2ae299392). -/
theorem cancel_of_sample_sums {s0 s1 s2 s3 t0 t1 t2 t3 q a2 a5 a0 : ℝ}
    (hpair : |s0| + (3 / 4 : ℝ) ^ 2 * |s1| ≤ q)
    (hs2 : |s2| ≤ a2) (hs5 : |s3| ≤ a5)
    (ht0 : |t0| ≤ 1) (ht2 : |t1| ≤ a2) (ht5 : |t2| ≤ a5)
    (ht0' : |t3| ≤ a0)
    (hq : q ≤ 23 / 20) (ha2 : a2 ≤ 1 / 4) (ha5 : a5 ≤ 11 / 20)
    (ha0 : a0 ≤ 21 / 50) :
    ((|s0| + (3 / 4 : ℝ) ^ 2 * |s1| + (3 / 4 : ℝ) ^ 6 * |s2|
        + (3 / 4 : ℝ) ^ 8 * |s3|) / (1 - (3 / 4 : ℝ) ^ 12) < 4 / 3)
      ∧ ((|t0| + (3 / 4 : ℝ) ^ 4 * |t1| + (3 / 4 : ℝ) ^ 6 * |t2|
        + (3 / 4 : ℝ) ^ 10 * |t3|) / (1 - (3 / 4 : ℝ) ^ 12)
        < 4 / 3) := by
  have hsums := PhiP4Samples.sample_sums_le hpair hs2 hs5 ht0 ht2 ht5
    ht0' hq ha2 ha5 ha0
  exact ⟨cancel_of_p4_le hsums.1, cancel_of_p4_le hsums.2⟩

end PhiP4PairBridge
