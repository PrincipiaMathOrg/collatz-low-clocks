import Collatz.Community.Ledger.TriplingForwardEndpointResidual

/-! Decidable forms of the hosted predicates used by the finite-spectrum proof, n-9fd023db9e. -/
namespace CollatzConjecture.TriplingSpectrumHostTests
open Function TriplingForwardEndpointResidual

def forwardB (B x : ℕ) : Bool :=
  (List.range (B.log2 + 2)).any fun i =>
    decide (0 < shortcutStep^[i] x ∧ 196609 * shortcutStep^[i] x ≤ B)

def wordB (x : ℕ) : Bool :=
  (List.range ((x+1).log2 + 1)).any fun a => decide (3^(2*a+35) ∣ 2^a*x+1)

def armsB (k : ℕ) : Bool :=
  let B := 10 + 144*k
  (forwardB B B || wordB B) && (forwardB B (9*B-1) || wordB (6*B-1))

theorem forwardB_spec (B x : ℕ) : forwardB B x = true ↔ forwardTest B x := by
  simp [forwardB, forwardTest, Nat.lt_succ_iff]

theorem wordB_spec (x : ℕ) : wordB x = true ↔ wordTest x := by
  simp [wordB, wordTest]

theorem armsB_spec (k : ℕ) : armsB k = true ↔ good k := by
  change _ ↔ (forwardTest _ _ ∨ wordTest _) ∧ (forwardTest _ _ ∨ wordTest _)
  simp [armsB, forwardB_spec, wordB_spec]

theorem forwardB_false (B x : ℕ) : forwardB B x = false ↔ ¬forwardTest B x := by
  rw [← forwardB_spec, Bool.eq_false_iff]

theorem armsB_false (k : ℕ) : armsB k = false ↔ ¬good k := by
  rw [← armsB_spec, Bool.eq_false_iff]

#print axioms forwardB_spec
#print axioms wordB_spec
#print axioms armsB_false
end CollatzConjecture.TriplingSpectrumHostTests
