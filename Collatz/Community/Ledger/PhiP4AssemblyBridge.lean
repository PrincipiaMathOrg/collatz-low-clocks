import Mathlib
import Collatz.Community.Ledger.PhiP4Reduction
import Collatz.Community.Ledger.PhiP4Samples
import Collatz.Community.Ledger.PhiP4PairBridge
import Collatz.Community.Ledger.PhiP4AbsBridge
import Collatz.Community.Ledger.PhiP4SupBridge
import Collatz.Community.Ledger.PhiP4QBridge
import Collatz.Community.Ledger.PhiP4ThreshBridge

/-! End-to-end explicit-hypothesis assemblies for the Phi P4 chain
(part lean-e20611497402, source note n-a2ae299392): samples taken at
contracting residues 5, 7 mod 9, or at arbitrary coprime residues
under a small uniform sup, already force both weighted sample sums
<= 129/100 and the (CANCEL) quotients < 4/3, composing
PhiP4ThreshBridge.beta57_abs_le_seven_tenths,
PhiP4SupBridge.coprime_residue_abs_le_of_sup,
PhiP4SupBridge.beta57_abs_le_of_sup and
PhiP4QBridge.cancel_of_sample_sup /
PhiP4ThreshBridge.cancel_of_sample_sup_sharp. Exact constants:
(27/64)(224/135) = 7/10, (21/16)(11272192/21109375)
= 2113536/3015625, (27/32)(112/135) = 7/10.

Explicit-hypothesis assembly only: the concrete identification
Phi_k(beta) = inc_k(-log_2 beta), the derivation of the sample
classes, and the bounds Q_k/a_c are NOT proved here; residues
0, 3, 6 mod 9 are NOT covered. -/

namespace PhiP4AssemblyBridge

open PhiP4Reduction

/-- Contracting-residue samples at two levels: if all eight samples
are Phi (k+1) at residues 5, 7 mod 9 and the level sups satisfy
M + N <= 224/135, both sample sums are <= 129/100 and each (CANCEL)
quotient is < 4/3. -/
theorem cancel_of_beta57_samples {Phi : ℕ → ℤ → ℝ} {k : ℕ}
    {β0 β1 β2 β3 γ0 γ1 γ2 γ3 : ℤ} {M N : ℝ}
    (hβ0 : β0 % 9 = 5 ∨ β0 % 9 = 7) (hβ1 : β1 % 9 = 5 ∨ β1 % 9 = 7)
    (hβ2 : β2 % 9 = 5 ∨ β2 % 9 = 7) (hβ3 : β3 % 9 = 5 ∨ β3 % 9 = 7)
    (hγ0 : γ0 % 9 = 5 ∨ γ0 % 9 = 7) (hγ1 : γ1 % 9 = 5 ∨ γ1 % 9 = 7)
    (hγ2 : γ2 % 9 = 5 ∨ γ2 % 9 = 7) (hγ3 : γ3 % 9 = 5 ∨ γ3 % 9 = 7)
    (h : PhiRecursion Phi)
    (hM : ∀ γ : ℤ, |Phi (k + 1) γ| ≤ M)
    (hN : ∀ γ : ℤ, |Phi k γ| ≤ N)
    (hMN : M + N ≤ 224 / 135) :
    ((|Phi (k + 1) β0| + (3 / 4 : ℝ) ^ 2 * |Phi (k + 1) β1|
        + (3 / 4 : ℝ) ^ 6 * |Phi (k + 1) β2|
        + (3 / 4 : ℝ) ^ 8 * |Phi (k + 1) β3| ≤ 129 / 100)
      ∧ (|Phi (k + 1) γ0| + (3 / 4 : ℝ) ^ 4 * |Phi (k + 1) γ1|
        + (3 / 4 : ℝ) ^ 6 * |Phi (k + 1) γ2|
        + (3 / 4 : ℝ) ^ 10 * |Phi (k + 1) γ3| ≤ 129 / 100))
    ∧ (((|Phi (k + 1) β0| + (3 / 4 : ℝ) ^ 2 * |Phi (k + 1) β1|
        + (3 / 4 : ℝ) ^ 6 * |Phi (k + 1) β2|
        + (3 / 4 : ℝ) ^ 8 * |Phi (k + 1) β3|)
        / (1 - (3 / 4 : ℝ) ^ 12) < 4 / 3)
      ∧ ((|Phi (k + 1) γ0| + (3 / 4 : ℝ) ^ 4 * |Phi (k + 1) γ1|
        + (3 / 4 : ℝ) ^ 6 * |Phi (k + 1) γ2|
        + (3 / 4 : ℝ) ^ 10 * |Phi (k + 1) γ3|)
        / (1 - (3 / 4 : ℝ) ^ 12) < 4 / 3)) :=
  PhiP4QBridge.cancel_of_sample_sup
    (PhiP4ThreshBridge.beta57_abs_le_seven_tenths hβ0 h hM hN hMN)
    (PhiP4ThreshBridge.beta57_abs_le_seven_tenths hβ1 h hM hN hMN)
    (PhiP4ThreshBridge.beta57_abs_le_seven_tenths hβ2 h hM hN hMN)
    (PhiP4ThreshBridge.beta57_abs_le_seven_tenths hβ3 h hM hN hMN)
    (PhiP4ThreshBridge.beta57_abs_le_seven_tenths hγ0 h hM hN hMN)
    (PhiP4ThreshBridge.beta57_abs_le_seven_tenths hγ1 h hM hN hMN)
    (PhiP4ThreshBridge.beta57_abs_le_seven_tenths hγ2 h hM hN hMN)
    (PhiP4ThreshBridge.beta57_abs_le_seven_tenths hγ3 h hM hN hMN)

/-- Coprime-residue samples under a small uniform sup: if all eight
samples are Phi (k+1) at residues coprime to 9 and the two-level
uniform sup satisfies M <= 11272192/21109375 (approx 0.534), each
sample is <= (21/16) M <= 2113536/3015625, so both sample sums are
<= 129/100 and each (CANCEL) quotient is < 4/3. -/
theorem cancel_of_coprime_samples {Phi : ℕ → ℤ → ℝ} {k : ℕ}
    {β0 β1 β2 β3 γ0 γ1 γ2 γ3 : ℤ} {M : ℝ}
    (hβ0 : β0 % 9 = 1 ∨ β0 % 9 = 2 ∨ β0 % 9 = 4 ∨ β0 % 9 = 5
      ∨ β0 % 9 = 7 ∨ β0 % 9 = 8)
    (hβ1 : β1 % 9 = 1 ∨ β1 % 9 = 2 ∨ β1 % 9 = 4 ∨ β1 % 9 = 5
      ∨ β1 % 9 = 7 ∨ β1 % 9 = 8)
    (hβ2 : β2 % 9 = 1 ∨ β2 % 9 = 2 ∨ β2 % 9 = 4 ∨ β2 % 9 = 5
      ∨ β2 % 9 = 7 ∨ β2 % 9 = 8)
    (hβ3 : β3 % 9 = 1 ∨ β3 % 9 = 2 ∨ β3 % 9 = 4 ∨ β3 % 9 = 5
      ∨ β3 % 9 = 7 ∨ β3 % 9 = 8)
    (hγ0 : γ0 % 9 = 1 ∨ γ0 % 9 = 2 ∨ γ0 % 9 = 4 ∨ γ0 % 9 = 5
      ∨ γ0 % 9 = 7 ∨ γ0 % 9 = 8)
    (hγ1 : γ1 % 9 = 1 ∨ γ1 % 9 = 2 ∨ γ1 % 9 = 4 ∨ γ1 % 9 = 5
      ∨ γ1 % 9 = 7 ∨ γ1 % 9 = 8)
    (hγ2 : γ2 % 9 = 1 ∨ γ2 % 9 = 2 ∨ γ2 % 9 = 4 ∨ γ2 % 9 = 5
      ∨ γ2 % 9 = 7 ∨ γ2 % 9 = 8)
    (hγ3 : γ3 % 9 = 1 ∨ γ3 % 9 = 2 ∨ γ3 % 9 = 4 ∨ γ3 % 9 = 5
      ∨ γ3 % 9 = 7 ∨ γ3 % 9 = 8)
    (h : PhiRecursion Phi)
    (hM : ∀ (j : ℕ) (γ : ℤ), j = k ∨ j = k + 1 → |Phi j γ| ≤ M)
    (hMle : M ≤ 11272192 / 21109375) :
    ((|Phi (k + 1) β0| + (3 / 4 : ℝ) ^ 2 * |Phi (k + 1) β1|
        + (3 / 4 : ℝ) ^ 6 * |Phi (k + 1) β2|
        + (3 / 4 : ℝ) ^ 8 * |Phi (k + 1) β3| ≤ 129 / 100)
      ∧ (|Phi (k + 1) γ0| + (3 / 4 : ℝ) ^ 4 * |Phi (k + 1) γ1|
        + (3 / 4 : ℝ) ^ 6 * |Phi (k + 1) γ2|
        + (3 / 4 : ℝ) ^ 10 * |Phi (k + 1) γ3| ≤ 129 / 100))
    ∧ (((|Phi (k + 1) β0| + (3 / 4 : ℝ) ^ 2 * |Phi (k + 1) β1|
        + (3 / 4 : ℝ) ^ 6 * |Phi (k + 1) β2|
        + (3 / 4 : ℝ) ^ 8 * |Phi (k + 1) β3|)
        / (1 - (3 / 4 : ℝ) ^ 12) < 4 / 3)
      ∧ ((|Phi (k + 1) γ0| + (3 / 4 : ℝ) ^ 4 * |Phi (k + 1) γ1|
        + (3 / 4 : ℝ) ^ 6 * |Phi (k + 1) γ2|
        + (3 / 4 : ℝ) ^ 10 * |Phi (k + 1) γ3|)
        / (1 - (3 / 4 : ℝ) ^ 12) < 4 / 3)) := by
  have hthr : (21 / 16 : ℝ) * M ≤ 2113536 / 3015625 := by
    linarith [hMle]
  exact PhiP4ThreshBridge.cancel_of_sample_sup_sharp hthr
    (PhiP4SupBridge.coprime_residue_abs_le_of_sup hβ0 h hM)
    (PhiP4SupBridge.coprime_residue_abs_le_of_sup hβ1 h hM)
    (PhiP4SupBridge.coprime_residue_abs_le_of_sup hβ2 h hM)
    (PhiP4SupBridge.coprime_residue_abs_le_of_sup hβ3 h hM)
    (PhiP4SupBridge.coprime_residue_abs_le_of_sup hγ0 h hM)
    (PhiP4SupBridge.coprime_residue_abs_le_of_sup hγ1 h hM)
    (PhiP4SupBridge.coprime_residue_abs_le_of_sup hγ2 h hM)
    (PhiP4SupBridge.coprime_residue_abs_le_of_sup hγ3 h hM)

/-- Contracting-residue samples under one uniform sup: if all eight
samples are Phi (k+1) at residues 5, 7 mod 9 and the two-level
uniform sup satisfies M <= 112/135, each sample is
<= (27/32) M <= 7/10, so both sample sums are <= 129/100 and each
(CANCEL) quotient is < 4/3. -/
theorem cancel_of_beta57_sup {Phi : ℕ → ℤ → ℝ} {k : ℕ}
    {β0 β1 β2 β3 γ0 γ1 γ2 γ3 : ℤ} {M : ℝ}
    (hβ0 : β0 % 9 = 5 ∨ β0 % 9 = 7) (hβ1 : β1 % 9 = 5 ∨ β1 % 9 = 7)
    (hβ2 : β2 % 9 = 5 ∨ β2 % 9 = 7) (hβ3 : β3 % 9 = 5 ∨ β3 % 9 = 7)
    (hγ0 : γ0 % 9 = 5 ∨ γ0 % 9 = 7) (hγ1 : γ1 % 9 = 5 ∨ γ1 % 9 = 7)
    (hγ2 : γ2 % 9 = 5 ∨ γ2 % 9 = 7) (hγ3 : γ3 % 9 = 5 ∨ γ3 % 9 = 7)
    (h : PhiRecursion Phi)
    (hM : ∀ (j : ℕ) (γ : ℤ), j = k ∨ j = k + 1 → |Phi j γ| ≤ M)
    (hMle : M ≤ 112 / 135) :
    ((|Phi (k + 1) β0| + (3 / 4 : ℝ) ^ 2 * |Phi (k + 1) β1|
        + (3 / 4 : ℝ) ^ 6 * |Phi (k + 1) β2|
        + (3 / 4 : ℝ) ^ 8 * |Phi (k + 1) β3| ≤ 129 / 100)
      ∧ (|Phi (k + 1) γ0| + (3 / 4 : ℝ) ^ 4 * |Phi (k + 1) γ1|
        + (3 / 4 : ℝ) ^ 6 * |Phi (k + 1) γ2|
        + (3 / 4 : ℝ) ^ 10 * |Phi (k + 1) γ3| ≤ 129 / 100))
    ∧ (((|Phi (k + 1) β0| + (3 / 4 : ℝ) ^ 2 * |Phi (k + 1) β1|
        + (3 / 4 : ℝ) ^ 6 * |Phi (k + 1) β2|
        + (3 / 4 : ℝ) ^ 8 * |Phi (k + 1) β3|)
        / (1 - (3 / 4 : ℝ) ^ 12) < 4 / 3)
      ∧ ((|Phi (k + 1) γ0| + (3 / 4 : ℝ) ^ 4 * |Phi (k + 1) γ1|
        + (3 / 4 : ℝ) ^ 6 * |Phi (k + 1) γ2|
        + (3 / 4 : ℝ) ^ 10 * |Phi (k + 1) γ3|)
        / (1 - (3 / 4 : ℝ) ^ 12) < 4 / 3)) := by
  have h7 : ∀ δ : ℤ, δ % 9 = 5 ∨ δ % 9 = 7 →
      |Phi (k + 1) δ| ≤ 7 / 10 := by
    intro δ hδ
    have hle := PhiP4SupBridge.beta57_abs_le_of_sup hδ h hM
    linarith [hle, hMle]
  exact PhiP4QBridge.cancel_of_sample_sup
    (h7 β0 hβ0) (h7 β1 hβ1) (h7 β2 hβ2) (h7 β3 hβ3)
    (h7 γ0 hγ0) (h7 γ1 hγ1) (h7 γ2 hγ2) (h7 γ3 hγ3)

end PhiP4AssemblyBridge
